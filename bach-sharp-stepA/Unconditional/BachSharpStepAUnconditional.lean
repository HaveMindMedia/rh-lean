import Main      -- leanprover-community/riemann-hypothesis: `LFunction_ne_zero_of_half_lt_re`
import BachSharpStepA

/-!
# Step A with GRH supplied by the riemann-hypothesis repository

Same pattern as upstream's `Unconditional/BachSharpUnconditional.lean`. Not part of the default
build: it needs riemann-hypothesis `507a75d91d` compiled at the same Lean/Mathlib pin.
-/

namespace BachSharp.StepA.Unconditional

theorem sharp_from_M0 (q : ℕ) [NeZero q] (hq : M0 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ sharpConst * Real.log q ^ 2 :=
  sharp_from_M0_of_GRH LFunction_ne_zero_of_half_lt_re q hq H hH

theorem sharp_of_gapA (hgap : SharpGapA) : SharpSubgroupBound ∧ SharpGeneratorBound :=
  sharp_of_GRH_of_gapA LFunction_ne_zero_of_half_lt_re hgap

end BachSharp.StepA.Unconditional

#print axioms BachSharp.StepA.Unconditional.sharp_from_M0
#print axioms BachSharp.StepA.Unconditional.sharp_of_gapA
