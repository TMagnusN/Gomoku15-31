import Lean.Elab.Command
import Gomoku.Certificate

/-!
The input file supplies moves, sets of replies, and line numbers.
The elaborator partitions a plan into small theorems to bound the kernel's
working memory. It supplies only `Eq.refl true` for the Boolean checks in
`certify` and `checkOpening`. In each case the kernel must reduce the check
to true. Splitting or decoding differently cannot establish a false result.
-/

namespace Gomoku.Replay

open Lean Elab Command

private structure Position where
  k : Nat
  b : Nat
  r : Nat
  p : Nat
  t : Nat

private structure Part where
  code : Expr
  mask : Nat
  size : Nat

private structure Input where
  bytes : ByteArray
  base : Name
  limit : Nat
  pos : Nat := 0
  pieces : Nat := 0
  nodes : Nat := 0

private abbrev Reader := StateT Input CommandElabM

private def byte : Reader Nat := do
  let s ← get
  if h : s.pos < s.bytes.size then
    set {s with pos := s.pos + 1}
    return s.bytes[s.pos].toNat
  else throwError "unexpected end of strategy at byte {s.pos}"

private def mask225 : Reader Nat := do
  let s ← get
  let mut m := 0
  if s.pos + 29 > s.bytes.size then throwError "incomplete cell mask at byte {s.pos}"
  for i in [0:29] do
    m := m ||| (s.bytes[s.pos + i]!.toNat <<< (8 * i))
  set {s with pos := s.pos + 29}
  return m

private def literal := mkRawNatLit

private def prove (name : Name) (type proof : Expr) : CommandElabM Unit := do
  liftCoreM <| addDecl (.thmDecl {name, levelParams := [], type, value := proof})

private def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)

private def cut (s : Position) (a : Part) : Reader Part := do
  let src ← get
  let id := src.base ++ Name.mkSimple ("part" ++ toString src.pieces)
  let args := #[s.k, s.b, s.r, s.p, s.t, a.mask].map literal
  let type := mkAppN (mkConst ``Answers) args
  let proof := mkApp (mkAppN (mkApp (mkConst ``certify) a.code) args) reflTrue
  prove id type proof
  modify fun st => {st with pieces := st.pieces + 1}
  let code := mkApp (mkAppN (mkConst ``Plan.proved) args) (mkConst id)
  return ⟨code, a.mask, 1⟩

private def merge (s : Position) (left right : Part) : Reader Part := do
  let lim := (← get).limit
  let a ← if left.size + right.size > lim && left.size ≥ right.size then cut s left else pure left
  let b ← if a.size + right.size > lim then cut s right else pure right
  return ⟨mkApp2 (mkConst ``Plan.join) a.code b.code, a.mask ||| b.mask, a.size + b.size⟩

private def after (s : Position) (x : Nat) : Position :=
  {s with k := s.k - 1, b := put s.b x, t := block s.t x}

private def replies : Nat → Position → Reader Part
  | 0, _ => throwError "strategy exceeds the stated bound"
  | fuel + 1, s => do
    let n ← byte
    if n == 0 then throwError "missing response"
    modify fun st => {st with nodes := st.nodes + 1}
    let mut acc : Option Part := none
    for _ in [:n] do
      let tag ← byte
      let a ← match tag with
        | 0 => do
          let q ← byte
          let i := (← byte) + (← byte) * 256
          let code := mkApp2 (mkConst ``Plan.threat) (literal q) (literal i)
          pure (Part.mk code (board ^^^ bit q) 1)
        | 1 | 2 => do
          let y ← if tag == 1 then byte else mask225
          let x ← byte
          let m := if tag == 1 then bit y else y
          let r := if tag == 1 then put s.r y else s.r
          let t := raiseRisk s.t (if tag == 1 then through y else spread y)
          let child := after {s with r, p := s.p ||| m, t} x
          let v ← replies fuel child
          let sub ← if v.size ≥ (← get).limit then cut child v else pure v
          let ctor := if tag == 1 then ``Plan.single else ``Plan.group
          pure (Part.mk (mkApp3 (mkConst ctor) (literal y) (literal x) sub.code) m (1 + sub.size))
        | _ => throwError "invalid branch type {tag}"
      acc ← match acc with
        | none => pure (some a)
        | some b => some <$> merge s b a
    match acc with
    | some a => return a
    | none => throwError "empty continuation"

private def build (y k : Nat) : Reader Unit := do
  let start : Position := ⟨k, bit 112, bit y, bit y, openingRisk y⟩
  let x ← byte
  let a ← replies k (after start x)
  let s ← get
  if s.pos != s.bytes.size then throwError "unused strategy bytes"
  let stone (z : Nat) := mkApp (mkConst ``bit) (literal z)
  let type := mkApp3 (mkConst ``Wins) (literal k) (stone 112) (stone y)
  let proof := mkApp5 (mkConst ``checkOpening) a.code (literal y) (literal k) (literal x) reflTrue
  prove s.base type proof

elab "replay_gomoku " name:ident y:num k:num file:str limit:num : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let base := (← getCurrNamespace) ++ name.getId
  let (_, s) ← (build y.getNat k.getNat).run {bytes, base, limit := limit.getNat}
  logInfo m!"{base} checked {s.nodes} nodes with {s.pieces} subproofs"

/-- Read a response table after a specified odd-length prefix. The emitted
    theorem states exactly which positions, budget and reply mask it covers.
    The caller proves legality of the prefix and completeness of the mask. -/
private def buildReplies (path : Array Nat) (k : Nat) : Reader Unit := do
  unless path.size % 2 == 1 do throwError "expected a Black move at the end of the prefix"
  let mut b := 0
  let mut w := 0
  let mut t := initialLines
  for x in path, i in [:path.size] do
    unless ready b w x do throwError "illegal move {x} at ply {i+1}"
    if i % 2 == 0 then
      b := put b x
      t := block t x
    else
      w := put w x
      t := raiseRisk t (through x)
  unless (← byte) == path.back! do throwError "wrong last move in response table"
  let a ← replies (k + 1) ⟨k, b, w, w, t⟩
  let s ← get
  if s.pos != s.bytes.size then throwError "unused response bytes"
  let args := #[k, b, w, w, t, a.mask].map literal
  let type := mkAppN (mkConst ``Answers) args
  let proof := mkApp (mkAppN (mkApp (mkConst ``certify) a.code) args) reflTrue
  prove s.base type proof

elab "replay_replies " name:ident k:num "[" path:num,* "]" file:str limit:num : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let base := (← getCurrNamespace) ++ name.getId
  let moves := path.getElems.map fun x => x.getNat
  let (_, s) ← (buildReplies moves k.getNat).run {bytes, base, limit := limit.getNat}
  logInfo m!"{base} checked {s.nodes} nodes with {s.pieces} subproofs"

end Gomoku.Replay
