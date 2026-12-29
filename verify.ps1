# Run from any directory with the pinned Lean toolchain installed.
$ErrorActionPreference = "Stop"
Push-Location -LiteralPath $PSScriptRoot
try {
    lake --no-cache --wfail build
    if ($LASTEXITCODE -ne 0) { throw "Lean build failed" }

    lake env lean -DwarningAsError=true Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Theorem audit failed" }

    lake env lean -DwarningAsError=true Tests.lean
    if ($LASTEXITCODE -ne 0) { throw "Rule or certificate test failed" }

    lake env leanchecker --fresh -v Gomoku
    if ($LASTEXITCODE -ne 0) { throw "Fresh kernel replay failed" }
    Write-Output "Gomoku.first_player_wins and Gomoku.at_most_120_exceptions passed all checks."
} finally {
    Pop-Location
}
