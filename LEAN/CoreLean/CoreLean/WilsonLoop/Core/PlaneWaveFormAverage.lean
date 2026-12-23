import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres

/-!
# The form at the plane waves sees only the fields of the cosets

## Main statements

* `planeWaveForm_congr_of_planeWaveAverage`: two bilinear forms that agree on the fields invariant
  under `T_p` have the same matrix at the plane waves of `p`.

## References

Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

open Matrix

noncomputable section

namespace CoreLean.WilsonLoop

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The form at the plane waves of `q` is that of its restriction to the averages over `T_p`. -/
private theorem planeWaveForm_bilinearComp_planeWaveAverage
    (Φ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ) (q : Site K) :
    planeWaveForm (Φ.bilinearComp (planeWaveAverage E q) (planeWaveAverage E q)) q =
      planeWaveForm Φ q := by
  rw [planeWaveForm, planeWaveForm, planeWaveAverage,
    matrixOf_bilinearCoeff_bilinearComp_fieldMatrixMap,
    conjTranspose_planeWaveMatrix_mul_transpose_mul_mul_planeWaveMatrix
      (translationAverage_mulVec_planeWaveField _ fun _ hs ↦ AddChar.mem_ker.1 hs)]

/-- **The form at the plane waves sees only the fields invariant under `T_p`** (Supplement
`S-sec:symbols`, "Cosets"): two bilinear forms which agree on the averages over `T_p` have the same
matrix at the plane waves of `p`. -/
theorem planeWaveForm_congr_of_planeWaveAverage
    {Φ Ψ : (Fin 4 × Site K → E) →L[ℝ] (Fin 4 × Site K → E) →L[ℝ] ℂ} {q : Site K}
    (h : ∀ x y, Φ (planeWaveAverage E q x) (planeWaveAverage E q y) =
      Ψ (planeWaveAverage E q x) (planeWaveAverage E q y)) :
    planeWaveForm Φ q = planeWaveForm Ψ q := by
  rw [← planeWaveForm_bilinearComp_planeWaveAverage Φ,
    ← planeWaveForm_bilinearComp_planeWaveAverage Ψ]
  congr 1
  ext x y
  exact h x y

end CoreLean.WilsonLoop
