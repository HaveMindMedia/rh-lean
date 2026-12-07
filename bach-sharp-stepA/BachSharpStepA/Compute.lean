/- Step A chunk. 11-27-2026. Builds on senamakel/conjectures-lean bach-sharp-grh (GPL-3.0). -/
import BachSharpStepACheck

/-! Chunk A0: every block `[a, a + max 1 ⌊a/2^10⌋)` of `16699000000000 ≤ q < 5 * 2 ^ 49` passes
the GRH budget uniform in `q` with constant `1657/1000`, log precision `1024` and cut-off
`P0 = 127`.

Evaluated by `native_decide` (one auxiliary axiom trusting the compiled evaluation of the
core-Lean checker `BachSharpStepACheck`; soundness `BachSharp.StepA.checkChunkP_sound`). -/

namespace BachSharp.StepA

theorem chunk_ok_A0 :
    checkChunkP 1657 1000 1024 10 127 16699000000000 (5 * 2 ^ 49) = true := by
  native_decide

end BachSharp.StepA
