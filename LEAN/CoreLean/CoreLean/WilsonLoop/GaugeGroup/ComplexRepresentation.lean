import CoreLean.LieAlgebra
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ExtendSelfAdjoint
import CoreLean.WilsonLoop.GaugeGroup.LieSpace
import CoreLean.WilsonLoop.GaugeGroup.OneParamProduct
import CoreLean.WilsonLoop.GaugeGroup.Representation

/-!
# The complexified differential of a representation and its exponential

[WL] reads the transports `π(U(J))` of the loops at complex fields, the configurations
`e^{iηH}e^{iηa'}U` of the large-field step (`lem:tensor-size`, `lem:tensor-members`), through
`π(e^{iX}) = e^{iπ_*(X)}` for `X ∈ 𝔤^c`, with the complex-linear extension `π_*` of the
differential and the bound `‖π_*(X)‖ ≤ c_π(‖X₁‖ + ‖X₂‖)`, `X = X₁ + iX₂` (the paragraph before
`eq:tensor-size-condition`).  This file builds these objects.

* The differential `A ↦ dπ(iA)` of `CoreLean.WilsonLoop.Irrep.differential` is additive
  (`Irrep.IsDifferential.add`), by the Lie product formula on both sides of `π`, hence real-linear
  on `𝔤` (`Irrep.differentialₗ`); [WL] and the Core take this for granted (Hall, Theorem 3.28).
* `π_*` is its complex-linear extension to `𝔤^c = 𝔤 ⊕ i𝔤` (`Irrep.complexDifferential`), with
  [WL]'s `‖π_*(X)‖ ≤ c_π(‖ℜX‖ + ‖ℑX‖)` on `𝔤^c` in the operator norm, hence `≤ 2c_π‖X‖`.
* `π_c(e^{iX}) := e^{iπ_*(X)}` (`Irrep.complexExp`) is entire in `X`, equals `π(e^{iX})` for
  `X ∈ 𝔤`, and has norm at most `e^{c_π(‖ℜX‖ + ‖ℑX‖)} ≤ e^{2c_π‖X‖}` on `𝔤^c`.

## Main definitions

* `CoreLean.WilsonLoop.Irrep.differentialₗ π hG`: `A ↦ dπ(iA)`, a real-linear map on
  `𝔤 = GaugeGroup.LieSpace hG`.
* `CoreLean.WilsonLoop.Irrep.complexDifferential π hG`: `π_*`, a continuous complex-linear map of
  `M_N(ℂ)` with `π_*(A) = -i dπ(iA)` on `𝔤`.
* `CoreLean.WilsonLoop.Irrep.complexExp π hG X`: `π_c(e^{iX}) = e^{iπ_*(X)}`.

## Main statements

* `CoreLean.WilsonLoop.Irrep.IsDifferential.add`: `dπ(i(A + B)) = dπ(iA) + dπ(iB)`.
* `CoreLean.WilsonLoop.Irrep.norm_complexDifferential_le_add`,
  `Irrep.norm_complexDifferential_le`: `‖π_*(X)‖ ≤ c_π(‖ℜX‖ + ‖ℑX‖) ≤ 2c_π‖X‖` for `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.Irrep.complexExp_of_mem_lie`: `π_c(e^{iA}) = π(e^{iA})` for `A ∈ 𝔤`.
* `CoreLean.WilsonLoop.Irrep.norm_complexExp_le_add`, `Irrep.norm_complexExp_le`:
  `‖π_c(e^{iX})‖ ≤ e^{c_π(‖ℜX‖ + ‖ℑX‖)} ≤ e^{2c_π‖X‖}` for `X ∈ 𝔤^c`.
* `CoreLean.WilsonLoop.Irrep.analyticAt_complexExp`: `X ↦ π_c(e^{iX})` is entire.

## Implementation notes

* The holomorphic extension of `π` to the complexified group `G^c` as a homomorphism (the
  universal complexification of a compact group) is not built: its well-definedness on `G^c`, where
  a matrix has several factorisations into exponentials, is a theorem of Lie theory which [WL]
  uses only through its values on exponentials.  The complexified transports are therefore read
  on the exponentials `e^{iX}`, `X ∈ 𝔤^c`, and on the moved configurations `e^{iB}V` through the
  exponents of their bonds (`Lattice/ComplexTransport.lean`).
* `π_*` is defined on all of `M_N(ℂ)` (`LinearMap.extendSelfAdjoint` of `A ↦ -i dπ(i proj A)` on
  the Hermitian matrices, `proj` the orthogonal projection onto `𝔤`), so that it is a continuous
  linear map of `M_N(ℂ)` with the analytic API of Mathlib; on `𝔤^c` it is the complex-linear
  extension of `A ↦ -i dπ(iA)`, and its values off `𝔤^c` are not used.
* The bounds are in the operator norm.  [WL] states `‖π(e^{iX})‖ ≤ e^{c'_π|X|}` with
  `c'_π = 2√N c_π` and the norm `|X|` of the test functions; it follows from
  `Irrep.norm_complexExp_le_add` as in [WL], by `‖X_j‖ ≤ √N|X_j|` for the parts `X_j ∈ 𝔤`
  (`GaugeGroup.LieSpace.norm_val_le`) and `|X_j| ≤ |X|`.

## References

* [WL] `eq:representation-constant`; the paragraph before `eq:tensor-size-condition` (proof of
  `lem:tensor-size`).
* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, Theorems 2.11, 2.14, 3.28.
-/

open Complex Filter Topology

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Irrep

/-- **The differential is additive** ([WL] uses that `dπ` is linear on `Lie G`, Hall,
Theorem 3.28): if `π(e^{itA}) = e^{tD}` and `π(e^{itB}) = e^{tD'}`, then
`π(e^{it(A + B)}) = e^{t(D + D')}`, by the Lie product formula
`(e^{itA/n} e^{itB/n})ⁿ → e^{it(A + B)}` in `G` (`GaugeGroup.tendsto_oneParam_mul_pow`) and in the
matrices of size `dim π` (upstream's `CoreLean.lie_product`), and the continuity of `π`. -/
theorem IsDifferential.add {π : Irrep G} {A B : Mat} (hA : A ∈ G.lie) (hB : B ∈ G.lie)
    (hAB : A + B ∈ G.lie) {D D' : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D)
    (h' : π.IsDifferential B D') : π.IsDifferential (A + B) (D + D') := by
  rw [isDifferential_iff hAB]
  intro t
  set g : ℕ → G.carrier := fun n ↦ (G.oneParam hA (t / n) * G.oneParam hB (t / n)) ^ n
  have hg : Tendsto g atTop (𝓝 (G.oneParam hAB t)) :=
    GaugeGroup.tendsto_oneParam_mul_pow hA hB hAB t
  have h1 := (π.continuous_toMatrix.tendsto _).comp hg
  have h2 : (fun n ↦ (π.toHom (g n) : Matrix (Fin π.dim) (Fin π.dim) ℂ)) = fun n : ℕ ↦
      (NormedSpace.exp ((n : ℂ)⁻¹ • (t • D)) * NormedSpace.exp ((n : ℂ)⁻¹ • (t • D'))) ^ n := by
    funext n
    have e (s : ℝ) (E : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
        (s / n : ℝ) • E = (n : ℂ)⁻¹ • (s • E) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
      congr 1
      push_cast
      ring
    simp only [g, map_pow, map_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul,
      (isDifferential_iff hA).1 h, (isDifferential_iff hB).1 h', e]
  have h3 := lie_product norm_one_mat_le (t • D) (t • D')
  rw [← smul_add, ← h2] at h3
  exact tendsto_nhds_unique h1 h3

/-! ### The differential as a real-linear map of `𝔤` -/

variable (π : Irrep G) (hG : G.LieInput)

open GaugeGroup.LieSpace in
/-- **The differential of `π` as a real-linear map of `𝔤`**: `A ↦ dπ(iA)` on the Euclidean space
`𝔤 = GaugeGroup.LieSpace hG` (Hall, Theorem 3.28; [WL] `eq:representation-constant`).  It is
additive by `IsDifferential.add`, which needs `𝔤` to be closed under addition (the first
sentence of `lem:lie-algebra` of the Core, `GaugeGroup.LieInput`). -/
def differentialₗ : GaugeGroup.LieSpace hG →ₗ[ℝ] Matrix (Fin π.dim) (Fin π.dim) ℂ where
  toFun X := π.differential (val_mem X)
  map_add' X Y := by
    have h := (π.isDifferential_differential (val_mem X)).add (val_mem X) (val_mem Y)
      (by rw [← map_add]; exact val_mem _) (π.isDifferential_differential (val_mem Y))
    rw [← map_add] at h
    exact (h.eq_differential _).symm
  map_smul' r X := by
    have h := (π.isDifferential_differential (val_mem X)).smul r
    rw [Complex.coe_smul, ← map_smul] at h
    exact (h.eq_differential _).symm

open GaugeGroup.LieSpace in
theorem differentialₗ_apply (X : GaugeGroup.LieSpace hG) :
    π.differentialₗ hG X = π.differential (val_mem X) :=
  rfl

@[simp]
theorem differentialₗ_mk {A : Mat} (hA : A ∈ G.lie) :
    π.differentialₗ hG (GaugeGroup.LieSpace.mk A hA) = π.differential hA :=
  rfl

/-! ### The complexified differential `π_*` -/

/-- **The complexified differential `π_*` of a representation** ([WL], the paragraph before
`eq:tensor-size-condition` in the proof of `lem:tensor-size`): the complex-linear map of `M_N(ℂ)`
with `π_*(A) = -i dπ(iA)` for `A ∈ 𝔤`, so that `π(e^{iA}) = e^{iπ_*(A)}`
(`Irrep.complexExp_of_mem_lie`), and `π_*(A + iB) = π_*(A) + iπ_*(B)` on `𝔤^c = 𝔤 ⊕ i𝔤`.  It is
the complex-linear extension (`LinearMap.extendSelfAdjoint`) of `A ↦ -i dπ(i proj A)` on the
Hermitian matrices, with the orthogonal projection `proj` onto `𝔤`; only its values on `𝔤^c`
are meaningful. -/
def complexDifferential : Mat →L[ℂ] Matrix (Fin π.dim) (Fin π.dim) ℂ :=
  LinearMap.toContinuousLinearMap
    ((-I) • (π.differentialₗ hG ∘ₗ GaugeGroup.LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype)).extendSelfAdjoint

/-- `π_*(A) = -i dπ(iA)` for `A ∈ 𝔤`. -/
theorem complexDifferential_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    π.complexDifferential hG A = -I • π.differential hA := by
  have e := (((-I) • (π.differentialₗ hG ∘ₗ GaugeGroup.LieSpace.proj hG ∘ₗ
      (selfAdjoint.submodule ℝ Mat).subtype))).extendSelfAdjoint_apply_coe ⟨A, hA.1⟩
  rw [complexDifferential, LinearMap.coe_toContinuousLinearMap']
  refine e.trans ?_
  change -I • π.differentialₗ hG (GaugeGroup.LieSpace.proj hG A) = _
  rw [GaugeGroup.LieSpace.proj_eq_mk hA, differentialₗ_mk]

/-- `‖π_*(A)‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` ([WL] `eq:representation-constant`). -/
theorem norm_complexDifferential_le_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    ‖π.complexDifferential hG A‖ ≤ π.repConst * ‖A‖ := by
  rw [π.complexDifferential_of_mem_lie hG hA, norm_smul, norm_neg, norm_I, one_mul]
  exact norm_le_repConst_mul hA (π.isDifferential_differential hA)

/-- **`‖π_*(X)‖ ≤ c_π (‖ℜX‖ + ‖ℑX‖)` for `X ∈ 𝔤^c`** ([WL], before `eq:tensor-size-condition`:
`‖π_*(X)‖ ≤ c_π(‖X₁‖ + ‖X₂‖)` for `X = X₁ + iX₂`, `X₁, X₂ ∈ 𝔤`): `π_*` is complex-linear, the real
and imaginary parts of `X` lie in `𝔤`, and `‖π_*(A)‖ ≤ c_π ‖A‖` on `𝔤`. -/
theorem norm_complexDifferential_le_add {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexDifferential hG X‖ ≤ π.repConst * (‖(ℜ X : Mat)‖ + ‖(ℑ X : Mat)‖) := by
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart X, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul, mul_add]
  exact add_le_add (π.norm_complexDifferential_le_of_mem_lie hG (GaugeGroup.realPart_mem_lie hX))
    (π.norm_complexDifferential_le_of_mem_lie hG (GaugeGroup.imaginaryPart_mem_lie hX))

/-- **`‖π_*(X)‖ ≤ 2 c_π ‖X‖` for `X ∈ 𝔤^c`**: `Irrep.norm_complexDifferential_le_add` with
`‖ℜX‖, ‖ℑX‖ ≤ ‖X‖`.  [WL] bounds the parts instead in the norm `|X|` of the test functions,
`‖X_j‖ ≤ √N |X_j| ≤ √N |X|`, whence `c'_π = 2√N c_π`. -/
theorem norm_complexDifferential_le {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexDifferential hG X‖ ≤ 2 * π.repConst * ‖X‖ := by
  refine (π.norm_complexDifferential_le_add hG hX).trans ?_
  have h₁ : ‖(ℜ X : Mat)‖ ≤ ‖X‖ := realPart.norm_le X
  have h₂ : ‖(ℑ X : Mat)‖ ≤ ‖X‖ := imaginaryPart.norm_le X
  nlinarith [π.repConst_nonneg]

/-! ### The exponential `π(e^{iX}) = e^{iπ_*(X)}` -/

/-- **The transport `π(e^{iX}) = e^{iπ_*(X)}` at `X ∈ 𝔤^c`** ([WL], before
`eq:tensor-size-condition` in the proof of `lem:tensor-size`): the holomorphic extension to the
complexified exponentials of `X ↦ π(e^{iX})` on `𝔤` (`Irrep.complexExp_of_mem_lie`), entire in `X`
(`Irrep.analyticAt_complexExp`), with `‖π(e^{iX})‖ ≤ e^{2c_π‖X‖}` on `𝔤^c`
(`Irrep.norm_complexExp_le`). -/
def complexExp (X : Mat) : Matrix (Fin π.dim) (Fin π.dim) ℂ :=
  NormedSpace.exp (I • π.complexDifferential hG X)

theorem complexExp_def (X : Mat) :
    π.complexExp hG X = NormedSpace.exp (I • π.complexDifferential hG X) :=
  rfl

/-- **`π_c(e^{iA}) = π(e^{iA})` for `A ∈ 𝔤`**: the complexified exponential extends the
representation along the exponential of `𝔤`. -/
theorem complexExp_of_mem_lie {A : Mat} (hA : A ∈ G.lie) :
    π.complexExp hG A = π.toHom ⟨expU (I • A), GaugeGroup.expU_I_smul_mem hA⟩ := by
  have e : (⟨expU (I • A), GaugeGroup.expU_I_smul_mem hA⟩ : G.carrier) = G.oneParam hA 1 :=
    Subtype.ext (by simp)
  rw [e, (isDifferential_iff hA).1 (π.isDifferential_differential hA) 1, one_smul, complexExp_def,
    π.complexDifferential_of_mem_lie hG hA, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

@[simp]
theorem complexExp_zero : π.complexExp hG 0 = 1 := by
  simp [complexExp_def]

/-- `π_c(e^{-iX}) π_c(e^{iX}) = 1`: the transport backwards along a bond. -/
theorem complexExp_neg_mul (X : Mat) : π.complexExp hG (-X) * π.complexExp hG X = 1 := by
  rw [complexExp_def, complexExp_def, map_neg, smul_neg,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl (I • π.complexDifferential hG X)).neg_left),
    neg_add_cancel, NormedSpace.exp_zero]

/-- `π_c(e^{iX}) π_c(e^{-iX}) = 1`. -/
theorem complexExp_mul_neg (X : Mat) : π.complexExp hG X * π.complexExp hG (-X) = 1 := by
  simpa using π.complexExp_neg_mul hG (-X)

/-- **`‖π(e^{iX})‖ ≤ e^{c_π(‖ℜX‖ + ‖ℑX‖)}` for `X ∈ 𝔤^c`** ([WL], before
`eq:tensor-size-condition`), in the operator norm, from `‖e^Y‖ ≤ e^{‖Y‖}` and
`Irrep.norm_complexDifferential_le_add`. -/
theorem norm_complexExp_le_add {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexExp hG X‖ ≤ Real.exp (π.repConst * (‖(ℜ X : Mat)‖ + ‖(ℑ X : Mat)‖)) := by
  refine (norm_exp_le_of_one norm_one_mat_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, norm_I, one_mul]
  exact π.norm_complexDifferential_le_add hG hX

/-- **`‖π(e^{iX})‖ ≤ e^{2c_π‖X‖}` for `X ∈ 𝔤^c`**, in the operator norm, from
`Irrep.norm_complexExp_le_add` and `‖ℜX‖, ‖ℑX‖ ≤ ‖X‖`.  [WL]'s `‖π(e^{iX})‖ ≤ e^{c'_π|X|}`,
`c'_π = 2√N c_π`, follows from `Irrep.norm_complexExp_le_add` instead, by `‖X_j‖ ≤ √N|X_j|` for
the parts `X_j ∈ 𝔤` (`GaugeGroup.LieSpace.norm_val_le`) and `|X_j| ≤ |X|`. -/
theorem norm_complexExp_le {X : Mat} (hX : X ∈ G.lieC) :
    ‖π.complexExp hG X‖ ≤ Real.exp (2 * π.repConst * ‖X‖) := by
  refine (norm_exp_le_of_one norm_one_mat_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul, norm_I, one_mul]
  exact π.norm_complexDifferential_le hG hX

/-- **The complexified exponential is entire**: `X ↦ e^{iπ_*(X)}` is analytic on `M_N(ℂ)`. -/
theorem analyticAt_complexExp (X : Mat) : AnalyticAt ℂ (π.complexExp hG) X :=
  (NormedSpace.exp_analytic _).comp ((I • π.complexDifferential hG).analyticAt X)

theorem analyticOnNhd_complexExp (s : Set Mat) : AnalyticOnNhd ℂ (π.complexExp hG) s :=
  fun X _ ↦ π.analyticAt_complexExp hG X

theorem differentiable_complexExp : Differentiable ℂ (π.complexExp hG) :=
  fun X ↦ (π.analyticAt_complexExp hG X).differentiableAt

theorem continuous_complexExp : Continuous (π.complexExp hG) :=
  (π.differentiable_complexExp hG).continuous

end Irrep

end WilsonLoop

end CoreLean
