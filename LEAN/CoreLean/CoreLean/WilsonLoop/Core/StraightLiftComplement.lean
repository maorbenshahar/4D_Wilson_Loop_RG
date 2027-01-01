module

public import CoreLean.LAGridExtend
public import CoreLean.WilsonLoop.Core.AdStableCurves
public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.BlockMeanTransports
public import CoreLean.WilsonLoop.Core.LandauGaugeComponents
public import CoreLean.WilsonLoop.Core.StraightLiftConfig

/-!
# The corrected straight lift on subspaces stable under the adjoint action

The transposed lift `𝓛ᵀ` of Supplement `lem:form-lift` is formed with the trace pairing of all
matrices. It maps the forms with values in `𝔤ᶜ` to such forms if and only if the lift `𝓛` preserves
the forms with values in the complement of `𝔤ᶜ` for the trace form. The lift preserves every
complex subspace which is stable under the adjoint action of the links, and the complement is one.

## Main statements

* `GaugeGroup.traceComplement`, `GaugeGroup.mem_lieC_iff_forall_trace`: the complement of `𝔤ᶜ` for
  the trace form; its complement is `𝔤ᶜ`.
* `MultiscaleAverages.exists_straightLift_mem_of_adStabilizer`: the torus lift preserves the
  subspaces which are stable under the adjoint action of the links.
* `MultiscaleAverages.exists_trace_straightLift_single_mul_eq_zero`: the case of the complement.
* `MultiscaleAverages.trace_straightLiftT_mul_eq_zero`: the duality with the transposed lift, which
  gives `MultiscaleAverages.exists_straightLiftT_mem_lieC`.

## Implementation notes

The bound on the plaquettes is needed only near the argument of the lift: the correction term
vanishes at the coarse bonds at which the defect `(Q₁ 𝒯 - 1)X` does, and the defect of a form
carried by one bond is carried within `6h + 2` of it.

## References

Supplement `lem:form-lift`(ii), (iv), `eq:lift-defect`, `lem:change-of-base`(iii).
Core `lem:lie-algebra`, `prop:relative-average`, `lem:average-domain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The complement of `𝔤ᶜ` for the trace form -/

/-- The normalised trace vanishes if and only if the trace does. -/
theorem ntr_eq_zero_iff {X : Mat} : ntr X = 0 ↔ X.trace = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ntr, Matrix.trace]
  · simp [ntr, hN.ne']

namespace GaugeGroup

open WilsonLoop SequenceOperators

variable {G : GaugeGroup N}

/-- The complement of `𝔤ᶜ` for the trace form: the matrices `X` with `tr XY = 0` for all
`Y ∈ 𝔤ᶜ`. -/
def traceComplement (hG : G.LieInput) : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.BilinForm.orthogonal traceMulForm (G.lieCSubmodule hG)

theorem mem_traceComplement {hG : G.LieInput} {X : Mat} :
    X ∈ traceComplement hG ↔ ∀ Y ∈ G.lieC, (X * Y).trace = 0 := by
  refine forall₂_congr fun Y _ ↦ ?_
  rw [traceMulForm_apply, ntr_eq_zero_iff, Matrix.trace_mul_comm]

/-- **`𝔤ᶜ` is its own double complement for the trace form** (Core `lem:lie-algebra`): the trace
form of all matrices is nondegenerate. -/
theorem mem_lieC_iff_forall_trace (hG : G.LieInput) {X : Mat} :
    X ∈ G.lieC ↔ ∀ Z : Mat, (∀ Y ∈ G.lieC, (Z * Y).trace = 0) → (X * Z).trace = 0 := by
  have h := LinearMap.BilinForm.orthogonal_orthogonal traceMulForm_nondegenerate
    (fun A B hAB ↦ by rwa [traceMulForm_comm]) (G.lieCSubmodule hG)
  rw [← mem_lieCSubmodule hG, ← h]
  refine forall_congr' fun Z ↦ imp_congr mem_traceComplement ?_
  rw [traceMulForm_apply, ntr_eq_zero_iff, Matrix.trace_mul_comm]

/-- `G` stabilises the complement of `𝔤ᶜ`, since `tr (Ad_g X) Y = tr X Ad_{g⁻¹} Y`. -/
theorem carrier_le_adStabilizer_traceComplement (hG : G.LieInput) :
    G.carrier ≤ (traceComplement hG).adStabilizer :=
  Submodule.le_adStabilizer fun g hg X hX ↦ mem_traceComplement.2 fun Y hY ↦ by
    rw [← ntr_eq_zero_iff, ntr_Ad_mul, ntr_eq_zero_iff]
    exact mem_traceComplement.1 hX _ (Ad_mem_lieC_of_mem (G.carrier.inv_mem hg) hY)

end GaugeGroup

/-! ### The lift on stable subspaces -/

namespace MultiscaleAverages

open RelativeAverage LatticePaths ConcretePairing RetainedUnit LatticeKappa Blocks BlockHolonomies
  AxialReference

variable {h m k j : ℕ}

/-- The blocks of a coarse bond whose first end is within `6h + 2` of a site lie in the box of
radius `5L` about the site. -/
theorem regB_union_subset_boxR (hj : j < k) {c : Site (nn h m k j)} {w : Site (nn h m k (j + 1))}
    (hw : dinf (up h m k j w) c ≤ 6 * h + 2) (μ : Fin 4) :
    RegB (up h m k j w) h ∪ RegB (cPlus (up h m k j w) μ h) h ⊆
      boxR c (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ))) (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ)) := by
  have hn := four_mul_add_two_le_nn h m k j hj
  intro z hz
  have hz' : Bm (up h m k j w) h z ∨ Bp (up h m k j w) h μ z := by
    rcases hz with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact .inl (bm_ofs hn hv)
    · right
      rw [cPlus, LatticePaths.ofs_ofs]
      exact bp_ofs hn (inP_shift hv)
  have hd : dinf z c ≤ 9 * h + 3 :=
    (dinf_triangle z (up h m k j w) c).trans (by have := dinf_le_of_inBoxB_up hz'; omega)
  refine ⟨fun i ↦ (z i - c i).valMinAbs, fun i ↦ ?_, funext fun i ↦ by simp [ofs]⟩
  have := abs_le.1 (GridMaps.dinf_le_iff_vma.1 hd i)
  constructor <;> push_cast at this ⊢ <;> omega

/-- **The torus lift preserves the subspaces which are stable under the adjoint action of the
links** (Supplement `lem:form-lift`(iv)). The threshold depends on `N` and `h` only, and the bound
on the plaquettes concerns the box of radius `5L` about the bond which carries the argument. -/
theorem exists_straightLift_mem_of_adStabilizer (N h : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {m k j : ℕ} (hj : j < k)
        {W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)} {V : Config N (nn h m k j)},
        V.IsGaugeField → (∀ ν z, V ν z ∈ W.adStabilizer) → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) d →
        ∀ (μ : Fin 4), ∀ X ∈ W, ∀ κ b, straightLift V hj ⊤ (single1 μ y X) κ b ∈ W := by
  have hs := Real.sqrt_nonneg (N : ℝ)
  set d : ℝ := (4096 * (Real.sqrt N + 1) * (2 * h + 1) ^ 2)⁻¹
  have hd : 0 < d := by positivity
  have hd₁ : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * d ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    gcongr
    linarith
  have hd₂ : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * d) ≤ 1 / 32 := by
    have e : Real.sqrt N * (4 * (2 * h + 1) ^ 2 * d) =
        4096 * Real.sqrt N * (2 * h + 1) ^ 2 * d / 1024 := by ring
    rw [e]
    linarith
  clear_value d
  refine ⟨d, hd, ?_⟩
  intro m k j hj W V hU hV y hP μ X hX κ b
  have hsingle (ν z) : single1 μ y X ν z ∈ W := by
    rw [single1_apply]
    split_ifs
    exacts [hX, W.zero_mem]
  have hcarried (ν z) (hz : single1 μ y X ν z ≠ 0) :
      dinf (up h m k j z) (up h m k j y) ≤ 0 := by
    obtain rfl : z = y := by
      by_contra hne
      exact hz ((single1_apply ..).trans (ite_eq_right fun e ↦ hne e.2))
    exact (dinf_self _).le
  -- the averages at the bonds of the defect
  have hQ (ν z) (hz : (Qstep h m k j V (straightStepT V (single1 μ y X)) - single1 μ y X) ν z ≠ 0)
      (B : Form1 N (nn h m k j)) (hB : ∀ κ w, B κ w ∈ W) : Qlin V (up h m k j z) ν h B ∈ W := by
    have hdist : dinf (up h m k j z) (up h m k j y) ≤ 6 * h + 2 :=
      (dinf_le_of_defect_ne_zero hj hcarried hz).trans (by omega)
    have hPz := hP.mono (regB_union_subset_boxR hj hdist ν) le_rfl
    refine Qlin_mem_of_adStabilizer hV hB
      (goodAt_of_plaqBoundHS hU (hPz.mono Set.subset_union_left le_rfl) hd₁)
      (goodAt_of_plaqBoundHS hU (hPz.mono Set.subset_union_right le_rfl) hd₁)
      ((loopsIn_of_plaqBoundHS hU hd.le hPz).mono fun U hU' ↦ hU'.trans hd₂)
  refine straightLift_mem_of_local V hj (H := W.adStabilizer)
    (fun _ hg _ ↦ W.Ad_mem_of_mem_adStabilizer hg) ⊤ (fun ν z _ ↦ hQ ν z) (fun ν z _ hz ↦ ?_)
    hsingle (fun _ _ _ ν z _ ↦ hV ν z) κ b
  refine fun Y hY ↦ faceInv_mem V ν z W (fun A hA ↦ hQ ν z hz _ fun ρ w ↦ ?_) hY
  exact Form1.cutOff_apply_mem (S := (W : Set (Matrix (Fin N) (Fin N) ℂ))) W.zero_mem
    (fun σ x _ ↦ straightStepT_mem_of_local V hj
      (fun _ hg _ ↦ W.Ad_mem_of_mem_adStabilizer hg) (fun _ _ ↦ hA) (fun _ _ _ ν z _ ↦ hV ν z) σ x)
    ρ w

/-- **The lift preserves the complement of `𝔤ᶜ` for the trace form** (Supplement
`lem:form-lift`(iv)), for a form carried by one bond. -/
theorem exists_trace_straightLift_single_mul_eq_zero (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {m k j : ℕ} (hj : j < k)
        {V : Config N (nn h m k j)}, IsGField G V → ∀ (y : Site (nn h m k (j + 1))),
        PlaqBoundHS V (boxR (up h m k j y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
          (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ))) d →
        ∀ (μ : Fin 4) (X : Matrix (Fin N) (Fin N) ℂ), (∀ Y ∈ G.lieC, (X * Y).trace = 0) →
          ∀ κ b, ∀ Y ∈ G.lieC, (straightLift V hj ⊤ (single1 μ y X) κ b * Y).trace = 0 := by
  have hLie := GaugeGroup.lieInput_of_isClosed hG
  obtain ⟨d, hd, H⟩ := exists_straightLift_mem_of_adStabilizer N h
  refine ⟨d, hd, fun hj V hV y hP μ X hX κ b ↦ ?_⟩
  exact GaugeGroup.mem_traceComplement.1 <| H hj (fun ν z ↦ G.unitary _ (hV ν z))
    (fun ν z ↦ GaugeGroup.carrier_le_adStabilizer_traceComplement hLie (hV ν z)) y hP μ X
    (GaugeGroup.mem_traceComplement.2 hX) κ b

/-- **Duality** (Supplement `lem:form-lift`(ii), (iv)): the value of `𝓛ᵀg` at a coarse bond is
orthogonal to `X` for the trace form if the values of the lift of the form `X` at this bond are
orthogonal to those of `g` at the bonds which the lift reads. -/
theorem trace_straightLiftT_mul_eq_zero (hj : j < k) {V : Config N (nn h m k j)}
    {g : Form1 N (nn h m k j)} {μ : Fin 4} {y : Site (nn h m k (j + 1))}
    {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : ∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 →
      (straightLift V hj ⊤ (single1 μ y X) κ b * g κ b).trace = 0) :
    (straightLiftT V hj ⊤ g μ y * X).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← ntr_eq_zero_iff, straightLiftT, ntr_mul_stepTranspose]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun κ _ ↦ sum_eq_zero fun b _ ↦ ?_)
  by_cases hb : dinf b (up h m k j y) ≤ 9 * h + 3
  · exact ntr_eq_zero_iff.2 (hX κ b hb)
  · rw [straightLift_apply_eq_zero V hj fun ν z hz ↦ ?_, zero_mul, ntr_eq_zero_iff,
      Matrix.trace_zero]
    rw [single1_apply]
    refine ite_eq_right ?_
    rintro ⟨-, rfl⟩
    exact absurd hz hb

end MultiscaleAverages

end CoreLean
