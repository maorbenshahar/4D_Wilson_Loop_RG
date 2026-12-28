module

public import CoreLean.WilsonLoop.Core.CellKernelMoments
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial
public import CoreLean.WilsonLoop.Proof.FamilyMoments

/-!
# The kernel of a cell of a family less its counterterm — Core `lem:cell-energy`

The end of the step "The moments" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`): the moments `T_{μκ,νλ}` of the kernel of a cell of
`𝐄 − β 𝒜` are at most `C E₀ (e^{−δ N} + e^{−δ N_r})`, `N = ℓ_𝕋/a_{j+1}`, `N_r = ℓ_r/a_{j+1}`, since
`β` is a coefficient of `𝐄` (`DensityConstants.exists_norm_polarisationMoment_subAction_le`).

## Main statements

* `DensityConstants.exists_isCellKernel_subAction`: the kernel, with the properties (W), (S),
  (Perm), (Dec) of `IsCellKernel`, and the bound of its moments.

## Implementation notes

* The Core's bound of these moments has the powers `M⁸ N⁸` and `M¹⁰`.  Here `M` is among the
  constants, and the power of `N` is absorbed by a smaller rate.

## References

* Core `lem:cell-energy`, the proof, "The kernel of the cell" and "The moments".
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

namespace DensityConstants

/-- **The kernel of a cell of a family less its counterterm, and its moments** (Core
`lem:cell-energy`, the proof, "The kernel of the cell" and "The moments"): for a simple group there
are numbers `C_K`, `C_T` and `ρ, δ_T > 0`, which depend on `L`, the numbers `P₀`, the block size
`M`, `α₀`, `α₁`, `κ` and `K₉` only, such that for every covariant family `𝐄` of regular terms with
the bound `E₀`, every coefficient `β` of it with the reference length `ℓ_r` and every cell `a`, the
second derivative of the part of the cell of `𝐄 − β 𝒜` has a kernel about the centre of the cell
with the properties (W), (S), (Perm), (Dec) of `IsCellKernel`, with the constant `C_K E₀` and the
rate `ρ`, whose moments `∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)` are at most
`C_T E₀ (e^{−δ_T ℓ_𝕋/a_{j+1}} + e^{−δ_T ℓ_r/a_{j+1}})`. -/
theorem exists_isCellKernel_subAction (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ) (K₉ : ℝ) :
    ∃ CK ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ CT ≥ (0 : ℝ), ∃ δT > (0 : ℝ),
      ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β →
      ∀ (z : ZoneChart C.seqDom Pp.setting.pair univ (j + 1) hj) (a : (C.pi (j + 1) hj).Idx),
        ∃ T : LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) →
            LBond (zoneT C.seqDom Pp.setting.pair univ (j + 1) hj) → ℂ,
          (∀ B₁ B₂, partialForm C.seqDom z (E.subAction β).toTermFamily (C.cellDomains hj
              (siteBox ((C.pi (j + 1) hj).centre a) (C.size / 4)) ((C.pi (j + 1) hj).sites a))
                B₁ B₂ = ∑ b, ∑ b', T b b' * Matrix.trace
              ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
          IsCellKernel (partialKernel T (C.cellPoint hj a)) (CK * E₀) ρ ∧
          ∀ μ κ' ν l, ‖pairMoment (partialKernel T (C.cellPoint hj a)) μ κ' ν l‖ ≤
            CT * E₀ * (Real.exp (-δT * C.cellNum (j + 1)) +
              Real.exp (-δT * (ℓr / C.L ^ (j + 1)))) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, le_rfl, 1, one_pos, 0, le_rfl, 1, one_pos, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  have hM : (0 : ℝ) < (L : ℝ) ^ eM := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  obtain ⟨Cm, hCm, δm, hδm, Hm⟩ :=
    exists_norm_polarisationMoment_subAction_le hsimple hL hP₀ eM hα₀ hα₁ K₉
  obtain ⟨α, hα, -, A, hA, Hreg⟩ :=
    exists_isRegular_subAction hL hP₀ eM hα₀ hα₁ (κ := κ) (by linarith) K₉
  obtain ⟨a₀, c₀, C₀, ha₀, hc₀, hC₀, Hnear⟩ := exists_hasNearBounds_toTermFamily (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨C_G, hC_G, HT⟩ := RegularFamily.IsRegular.exists_norm_pairMoment_partialKernel_le hsimple
    G.lieInput_of_compactSpace
  set ρ := min (P₀.δ / 2) ((L : ℝ) ^ eM)⁻¹ / 2
  have hρ : 0 < ρ := half_pos (lt_min (half_pos P₀.δ_pos) (inv_pos.2 hM))
  set A₁ := (C₀ / min (min α α₁) a₀) ^ 2 * A
  have hA₁ : 0 ≤ A₁ := by positivity
  set D := kernelDecayConst ρ * expMoment 4 2 (ρ / 2)
  have hD : 0 ≤ D := mul_nonneg (kernelDecayConst_nonneg _) (expMoment_nonneg _ _)
  set S := 2 ^ 13 * ((13 : ℕ).factorial / (ρ / 4) ^ 13 * Real.exp (ρ / 4))
  set δT := min δm (min (1 / (4 * (L : ℝ) ^ eM)) (ρ / 4))
  have hδT : 0 < δT := lt_min hδm (lt_min (by positivity) (by positivity))
  set M₄ := ((L : ℝ) ^ eM) ^ 4
  refine ⟨C_G * M₄ * A₁, by positivity, ρ, hρ, M₄ * (Cm + N * D * A₁ * Real.exp 3) +
    10 * S * (C_G * M₄ * A₁ * Real.exp (2 * ρ)), by positivity, δT, hδT, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ hE hcov ℓr β hℓ hβ z a
  subst hCL
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have h21 := c.minimiser.twentyOne_mul_le_R₂
  have hLe : C.L ≤ C.L ^ c.eMc :=
    ((by omega : C.L ≤ c.minimiser.R₂).trans (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos)).trans
      c.R₂_mul_M₁_le
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hCM' : (C.M : ℝ) = (C.L : ℝ) ^ eM := by simp [CubeSystem.M, hCM]
  have hE' := Hreg C rfl hCM c hc Pp hPp hβd hj E hE hℓ hβ
  have hNB := Hnear Pp rfl hPp hL hβd hj z _ hα hα₁ hE'
  have hF : ∀ s, c.familyTotal hj (E.subAction β) ∘
      permField (GaugeGroup.LieSpace c.hG) (translateBond s) 1 =ᶠ[𝓝 0]
        c.familyTotal hj (E.subAction β) := fun s ↦ by
    rw [← LatticeSymm.fieldEquiv_translation]
    exact hcov.subAction hc β _
  have hm := Hm C rfl hCM c hc Pp hPp hβd hj E (by linarith) hE hcov hℓ hβ
  obtain ⟨T, hT, hK, hmom⟩ := HT hP₀ hPp hL hc (c.fits_torus hj) (by omega) hLe hα hα₁ hE' hNB hκ hρ
    (by simp only [ρ]; linarith [min_le_left (P₀.δ / 2) ((C.L : ℝ) ^ eM)⁻¹]) (by
      rw [hCM', mul_div_cancel₀ _ two_ne_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
        (inv_mul_cancel₀ hM.ne')) hF hm a
  have hconst : C_G * (C.M : ℝ) ^ 4 * ((C₀ / min (min α α₁) a₀) ^ 2 * (A * E₀)) =
      C_G * M₄ * A₁ * E₀ := by
    rw [hCM']
    ring
  refine ⟨T, hT, hconst ▸ hK, fun μ κ' ν l ↦ (hmom μ κ' ν l).trans ?_⟩
  rw [hconst, hCM']
  -- the exponentials
  set n : ℝ := ((C.cellNum (j + 1) : ℕ) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnum : (((C.pi (j + 1) hj).num : ℕ) : ℝ) / 4 - 3 = 1 / (4 * (C.L : ℝ) ^ eM) * n - 3 := by
    have h : n = C.L ^ eM * ((C.pi (j + 1) hj).num : ℝ) := by
      rw [← hCM', ← Nat.cast_mul, ← C.cellNum_eq_M_mul_num_pi hj]
    rw [h]
    field_simp
  have hℓ' : 0 ≤ ℓr / (C.L : ℝ) ^ (j + 1) := by positivity
  set X := Real.exp (-δT * n)
  set Y := Real.exp (-δT * (ℓr / C.L ^ (j + 1)))
  have hX : 0 ≤ X := (Real.exp_pos _).le
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have hδ₁ : δT ≤ δm := min_le_left _ _
  have hδ₂ : δT ≤ 1 / (4 * (C.L : ℝ) ^ eM) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δT ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have e₁ : Real.exp (-δm * n) ≤ X := Real.exp_le_exp.2 (by nlinarith)
  have e₂ : Real.exp (-δm * (ℓr / C.L ^ (j + 1))) ≤ Y := Real.exp_le_exp.2 (by nlinarith)
  have e₃ : Real.exp (-(((C.pi (j + 1) hj).num : ℝ) / 4 - 3)) ≤ Real.exp 3 * X := by
    rw [hnum, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [mul_le_mul_of_nonneg_right hδ₂ hn]
  have e₄ : (n + 2) ^ 13 * Real.exp (-ρ * (n / 2 - 2)) ≤ S * (Real.exp (2 * ρ) * X) := by
    have h₁ : (n + 2) ^ 13 ≤ 2 ^ 13 * (1 + n) ^ 13 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ := Real.one_add_pow_mul_exp_neg_le 13 (ε := ρ / 4) (by positivity) hn
    have h₃ : Real.exp (-ρ * (n / 2 - 2)) =
        Real.exp (-(ρ / 4 * n)) * (Real.exp (2 * ρ) * Real.exp (-(ρ / 4 * n))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have h₄ : Real.exp (-(ρ / 4 * n)) ≤ X :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hδ₃ hn])
    rw [h₃, ← mul_assoc]
    refine mul_le_mul ((mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_)
      (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos _).le) (by positivity) (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have t₁ := mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (mul_nonneg hCm hE₀)
  have t₂ := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ N * D * (A₁ * E₀) by positivity)
  have t₃ := mul_le_mul_of_nonneg_left e₄ (show 0 ≤ 10 * (C_G * M₄ * A₁ * E₀) by positivity)
  have t₄ := mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (show 0 ≤ M₄ by positivity)
  have s₁ : 0 ≤ M₄ * (N * D * A₁ * Real.exp 3) * E₀ * Y := by positivity
  have s₂ : 0 ≤ 10 * S * (C_G * M₄ * A₁ * Real.exp (2 * ρ)) * E₀ * Y := by positivity
  linear_combination t₄ + t₃ + s₁ + s₂

end DensityConstants

end WilsonLoop

end CoreLean
