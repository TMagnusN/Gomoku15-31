import Gomoku.Symmetry

/-!
Each entry pairs a first White reply with its own move bound and a proof.
The table is tested on all 224 replies. The ordering of entries and the
choice of representatives need no assumptions about the certificate files.
-/

namespace Gomoku

structure Branch where
  reply : Nat
  remaining : Nat
  win : Wins remaining (bit 112) (bit reply)

def branch {k y : Nat} (win : Wins k (bit 112) (bit y)) : Branch := ⟨y, k, win⟩

def Covered (lines : List Branch) (cap : Nat → Nat) : Prop :=
  ∀ y : Fin 225, y.val ≠ 112 →
    lines.any (fun a => a.reply == rep y.val && a.remaining ≤ cap y.val) = true

instance (lines : List Branch) (cap : Nat → Nat) : Decidable (Covered lines cap) := by
  unfold Covered
  infer_instance

variable {lines : List Branch} {cap : Nat → Nat}

theorem Covered.representative (h : Covered lines cap) (y : Nat) (hy : y < 225) (he : y ≠ 112) :
    Wins (cap y) (bit 112) (bit (rep y)) := by
  obtain ⟨entry, _, ok⟩ := List.any_eq_true.mp (h ⟨y, hy⟩ he)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  rw [← ok.1]
  exact entry.win.more ok.2

theorem Covered.answer (h : Covered lines cap) (y : Nat) (hy : y < 225) (he : y ≠ 112) :
    Wins (cap y) (bit 112) (bit y) :=
  win_of_rep hy (h.representative y hy he)

end Gomoku
