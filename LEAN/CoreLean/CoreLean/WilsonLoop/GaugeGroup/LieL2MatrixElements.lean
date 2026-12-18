import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates
import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# Holomorphic extensions of the matrix elements of diagonal compressions

The real linear maps of `𝔤` of the Core are often compressions `proj ∘ T ∘ val` of complex linear
maps `T` of `M_N(ℂ)` (`LieSpace.compress`), and operators on the `ℓ²` functions with values in `𝔤`
are often diagonal families of them: the map `ν ↦ (L q_c ν(c))_c` of the central bonds of the unit
lattice is one (Core `lem:unit-average-bond`(i), `def:unit-average`(ii)).  The matrix element
`⟪X, compress T Y⟫` is the real part of the complex number `ntr(X^* T Y)`, which is complex
linear in `T` (`LieSpace.inner_compress`).  So if the maps `T` depend holomorphically on a complex
parameter, the matrix elements of the diagonal operator are the real parts of the holomorphic
functions `Σ_c ntr(u_c^* T_c(z) w_c)`, bounded by `N sup_c ‖T_c(z)‖ ‖u‖ ‖w‖`; this is the hypothesis
of Cauchy's estimates for the operators (`HasBoundedHolomorphicMatrixElements`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.inner_compress`: `⟪X, compress T Y⟫ = Re ntr(X^* T Y)`.
* `CoreLean.GaugeGroup.LieSpace.norm_ntr_conjTranspose_val_mul_le`: `|ntr(X^* T Y)| ≤ N ‖T‖ |X| |Y|`
  for a complex linear map `T` of `M_N(ℂ)`, with the operator norm of `M_N(ℂ)`.
* `HasBoundedHolomorphicMatrixElements.of_compress`: the matrix elements of a family of diagonal
  operators on `ℓ²(ι, 𝔤)` whose blocks along every line are, near `x`, the compressions of complex
  linear maps holomorphic and bounded on a disc have bounded holomorphic extensions.

## References

* Supplement `S-lem:top-taylor`(ii), proof: the operators at the complex pairs are holomorphic and
  bounded, and Cauchy's estimate bounds their coefficients.
* Core `def:group`(ii) (the scalar product `Re tr X^* Y` of `𝔤`), `lem:unit-average-bond`(i).
-/

open Metric Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The matrix elements of a compression**: `⟪X, compress T Y⟫ = Re ntr(X^* T Y)`. -/
theorem inner_compress (T : Mat →ₗ[ℝ] Mat) (X Y : LieSpace hG) :
    inner ℝ X (compress hG T Y) = (ntr ((val X)ᴴ * T (val Y))).re := by
  rw [compress_apply, inner_proj, traceForm_apply]

/-- **The bound of the complex matrix elements of a complex linear map**:
`|ntr(X^* T Y)| ≤ N ‖T‖ |X| |Y|`, `‖T‖` the operator norm for the operator norm of `M_N(ℂ)` and
`|X|`, `|Y|` the norms of `𝔤` (`norm_val_le`). -/
theorem norm_ntr_conjTranspose_val_mul_le [NeZero N] (T : Mat →L[ℂ] Mat) (X Y : LieSpace hG) :
    ‖ntr ((val X)ᴴ * T (val Y))‖ ≤ N * ‖T‖ * ‖X‖ * ‖Y‖ := by
  have hN : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  calc ‖ntr ((val X)ᴴ * T (val Y))‖ ≤ ‖(val X)ᴴ * T (val Y)‖ :=
        (norm_ntr_le_hs (NeZero.pos N) _).trans (hs_le_opNorm (NeZero.pos N) _)
    _ ≤ ‖val X‖ * (‖T‖ * ‖val Y‖) := by
        rw [← l2_opNorm_conjTranspose (val X)]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
    _ ≤ (Real.sqrt N * ‖X‖) * (‖T‖ * (Real.sqrt N * ‖Y‖)) := by
        gcongr
        exacts [norm_val_le X, norm_val_le Y]
    _ = Real.sqrt N ^ 2 * ‖T‖ * ‖X‖ * ‖Y‖ := by ring
    _ = N * ‖T‖ * ‖X‖ * ‖Y‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]

end CoreLean.GaugeGroup.LieSpace

open CoreLean GaugeGroup LieSpace

namespace HasBoundedHolomorphicMatrixElements

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  {f : X → L2 hG ι →L[ℝ] L2 hG ι} {x : X} {ρ M : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The matrix elements of diagonal compressions of bounded holomorphic maps extend
holomorphically**: let `f` be a family of operators on the `ℓ²` functions on `ι` with values in
`𝔤`.  If along every line `t ↦ x + t • v`, `‖v‖ ≤ 1`, there are complex linear maps `T_i(z)` of
`M_N(ℂ)`, `i ∈ ι`, complex differentiable in `z` and of norm at most `M` on the disc of radius `ρ`
about `0`, such that at the real `t` near `0` the operator `f (x + t • v)` acts at every `i` as the
compression of `T_i(t)` (`LieSpace.compress`), then the matrix elements of `f` extend
holomorphically to the disc with the bound `N M`: the extensions are `Σ_i ntr(u_i^* T_i(z) w_i)`
(`LieSpace.inner_compress`, `LieSpace.norm_ntr_conjTranspose_val_mul_le`, `of_re`). -/
theorem of_compress (hM : 0 ≤ M)
    (h : ∀ v : X, ‖v‖ ≤ 1 → ∃ T : ι → ℂ → Mat →L[ℂ] Mat,
      (∀ i, DifferentiableOn ℂ (T i) (ball 0 ρ)) ∧ (∀ i, ∀ z ∈ ball (0 : ℂ) ρ, ‖T i z‖ ≤ M) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ w i, (f (x + t • v) w).ofLp i =
        compress hG ((T i t : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) (w.ofLp i)) :
    HasBoundedHolomorphicMatrixElements f x ρ (N * M) := by
  refine of_re fun v hv ↦ ?_
  obtain ⟨T, hT, hTM, hf⟩ := h v hv
  refine ⟨fun z u w ↦ ∑ i, ntr ((val (u.ofLp i))ᴴ * T i z (val (w.ofLp i))),
    fun u w ↦ ?_, fun z hz u hu w hw ↦ ?_, ?_⟩
  · -- complex differentiable: a sum of complex linear functions of the maps `T_i(z)`
    refine DifferentiableOn.fun_sum fun i _ ↦ ?_
    have hl : Differentiable ℂ fun Z : Mat ↦ ntr ((val (u.ofLp i))ᴴ * Z) := by
      simp only [ntr]
      exact (differentiable_const _).mul
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.differentiable.comp
          ((differentiable_const _).mul differentiable_id))
    exact hl.comp_differentiableOn ((hT i).clm_apply (differentiableOn_const _))
  · -- bounded by `N M ‖u‖ ‖w‖` (Cauchy–Schwarz over `ι`)
    have hcs : ∑ i, ‖u.ofLp i‖ * ‖w.ofLp i‖ ≤ ‖u‖ * ‖w‖ := by
      rw [PiLp.norm_eq_of_L2 u, PiLp.norm_eq_of_L2 w]
      exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc ‖∑ i, ntr ((val (u.ofLp i))ᴴ * T i z (val (w.ofLp i)))‖
        ≤ ∑ i, N * M * (‖u.ofLp i‖ * ‖w.ofLp i‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_ntr_conjTranspose_val_mul_le _ _ _).trans ?_
          have := hTM i z hz
          have h0 := norm_nonneg (u.ofLp i)
          have h1 := norm_nonneg (w.ofLp i)
          calc (N : ℝ) * ‖T i z‖ * ‖u.ofLp i‖ * ‖w.ofLp i‖
              ≤ N * M * ‖u.ofLp i‖ * ‖w.ofLp i‖ := by gcongr
            _ = N * M * (‖u.ofLp i‖ * ‖w.ofLp i‖) := by ring
      _ = N * M * ∑ i, ‖u.ofLp i‖ * ‖w.ofLp i‖ := by rw [Finset.mul_sum]
      _ ≤ N * M * (1 * 1) := by
          gcongr
          exact hcs.trans (mul_le_mul hu hw (norm_nonneg _) zero_le_one)
      _ = N * M := by ring
  · filter_upwards [hf] with t ht u w
    rw [Complex.re_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht w i, inner_compress]
    rfl

end HasBoundedHolomorphicMatrixElements
