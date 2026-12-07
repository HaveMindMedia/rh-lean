/-
Step A of Bach's sharp constant: the uniform block test of senamakel/conjectures-lean
(conjectures/bach-sharp-grh, BachSharpCheck.lean; lls-grh LLSCheck.lean, GPL-3.0) with the
cut-off P0 of the uniform budget as a parameter instead of the fixed 53. Derived work of those
files; same licence. 11-27-2026.
-/
import BachSharpCheck

/-!
# Uniform block checker with a free cut-off `P0` (core Lean only, untrusted)

`unifOKP P0 d` is lls-grh's `LLS.Check.unifOK d` with `53` replaced by `P0` (and the side
conditions `2 ≤ P0 ≤ NP` checked). `checkChunkP cn cd m w P0 lo hi` walks the blocks
`[a, a + max 1 ⌊a/2^w⌋)` as `BachSharp.Check.checkChunkC` does, with `x = ⌊(cn/cd) La²⌋`, and
asks every block to pass the uniform budget with cut-off `P0`. There is no per-modulus fallback.
Soundness: `BachSharpStepA/Sound.lean`.
-/

namespace BachSharp.StepA

open LLS.Check BachSharp.Check

/-- The uniform budget with cut-off `P0` is positive on the whole block. -/
def unifOKP (P0 : Nat) (d : BD) : Bool :=
  let lP := logLo P0 MP
  let hP := logHi P0 MP
  let bl := betLo d.x d.s1 d.s2 d.l1 hP (P0 : Rat)
  let bh := betHi d.x d.s1 d.s2 d.l2 lP (P0 : Rat)
  let small := primesL.filter (· < P0)
  decide (2 ≤ P0) && decide (P0 ≤ NP) && decide (0 < lP) &&
  decide (bh ≤ k1 d.x d.s1 d.s2 d.l1) && small.all (fun p => peOK d (mkPE p)) &&
  decide (0 < Bq d - bh * d.Lb
    - (small.map fun p => pos (wOf d (mkPE p) - bl * (mkPE p).lo)).sum)

def blockOKP (cn cd m P0 a b : Nat) : Bool :=
  let d := mkBDC cn cd m a b
  decide (0 ≤ d.La) && decide ((d.x : Rat) ≤ (cn : Rat) * d.La * d.La / (cd : Rat)) &&
  sideOK d && unifOKP P0 d

/-- Blocks `[a, a + max 1 ⌊a/2^w⌋)` up to `hi`. -/
def goP (cn cd m w P0 hi : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, a =>
    if hi ≤ a then true
    else
      let b := min hi (a + max 1 (a >>> w))
      blockOKP cn cd m P0 a b && goP cn cd m w P0 hi fuel b

/-- The check for `lo ≤ q < hi` (`3 ≤ lo`) with constant `cn/cd` and cut-off `P0`. -/
def checkChunkP (cn cd m w P0 lo hi : Nat) : Bool :=
  decide (3 ≤ lo) && decide (1 ≤ m) && decide (0 < cd) && goP cn cd m w P0 hi (hi - lo) lo

end BachSharp.StepA
