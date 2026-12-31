module

public import CoreLean.RelativeAverageLevels
public import CoreLean.WilsonLoop.Core.AverageGaugeField
public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
public import CoreLean.WilsonLoop.Core.TwoLatticeProducts

/-!
# The averaged forms at two gauge fields

## Main statements

* `MultiscaleAverages.norm_Q2step_sub_Q2step_le`: the averages of a `2`-form at two gauge fields.
* `MultiscaleAverages.Q2step_mem_lieC`, `RelativeAverage.blockAvg_mem_lieC`, `Ds2_mem_lieC`,
  `D0_mem_lieC`: the averages and the differences preserve `𝔤ᶜ`.
* `SecondEntryForms.isOfSizeOn_univ_of_norm_le`: on the lattice of spacing `a₀` the Hölder
  quotients are bounded by the suprema.

## References

Supplement `lem:change-of-base`(iii), `eq:two-form-average`.
Core `def:differences`, `eq:block-average`, `def:local-divergence-form`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean

open SpaceStability LatticePaths LatticeKappa Transports BlockHolonomies BlockPaths Blocks
open MultiscaleAverages RelativeAverage AverageHolo RegularAverages ConcretePairing

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The averages of the forms -/

namespace MultiscaleAverages

variable {h m k j : ℕ} {V V' : Config N (nn h m k j)} {K : Form2 N (nn h m k j)}
  {μ ν : Fin 4} {y : Site (nn h m k (j + 1))}

/-- The average of a `2`-form preserves `𝔤ᶜ` (Supplement `eq:two-form-average`). -/
theorem Q2step_mem_lieC (hG : G.LieInput) (hV : IsGField G V)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) ∈ G.lieC) :
    Q2step h m k j V K μ ν y ∈ G.lieC := by
  rw [Q2step_apply, WilsonLoop.meanTransport]
  refine (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sum_mem fun x _ ↦ (G.lieCSubmodule hG).sum_mem fun a ha ↦
      (G.lieCSubmodule hG).sum_mem fun b hb ↦ ?_))
  exact G.Ad_mem_lieC_of_mem_carrier (hV.hol_mem _) (hK x a (mem_range.1 ha) b (mem_range.1 hb))

/-- The average of a `2`-form is a `2`-form (Supplement `eq:two-form-average`). -/
theorem Q2step_swap
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      K ν μ (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν) =
        -K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)) :
    Q2step h m k j V K ν μ y = -Q2step h m k j V K μ ν y := by
  simp only [Q2step_apply, WilsonLoop.meanTransport, ← smul_neg, ← sum_neg_distrib]
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
  rw [add_right_comm, hK x a (mem_range.1 ha) b (mem_range.1 hb), Ad_neg]

/-- The average of a `2`-form at a gauge field is bounded by the supremum of the form. -/
theorem norm_Q2step_le (hV : V.IsGaugeField) {D : ℝ} (hD : 0 ≤ D)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      ‖K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)‖ ≤ D) :
    ‖Q2step h m k j V K μ ν y‖ ≤ D := by
  have := WilsonLoop.norm_Q2step_sub_map_le V V K K 0 μ ν y hD fun x a ha b hb z hz ↦ by
    subst hz
    rw [LinearMap.zero_apply, sub_zero, uG, SupportCont.opNorm_Ad_unitary (hol_isU hV _)]
    exact hK x a ha b hb
  simpa using this

/-- **The averages of a `2`-form at two gauge fields** (Supplement `lem:change-of-base`(iii), the
operators): the transports run along paths of at most `4L` bonds. -/
theorem norm_Q2step_sub_Q2step_le [NeZero N] (hj : j < k) (hV : V.IsGaugeField)
    (hV' : V'.IsGaugeField) {ε D : ℝ} (hε : ∀ ρ z, ‖(V ρ z : Mat) - V' ρ z‖ ≤ ε) (hne : μ ≠ ν)
    (hK : ∀ x : Pts h, ∀ a < 2 * h + 1, ∀ b < 2 * h + 1,
      ‖K μ ν (ofs (up h m k j y) (offP h x) + a • unit _ μ + b • unit _ ν)‖ ≤ D) :
    ‖Q2step h m k j V K μ ν y - Q2step h m k j V' K μ ν y‖ ≤ 8 * (2 * h + 1 : ℕ) * ε * D := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε 0 0)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hK (ctr h) 0 (by omega) 0 (by omega))
  refine WilsonLoop.norm_Q2step_sub_map_le V V' K K LinearMap.id μ ν y (by positivity)
    fun x a ha b hb z hz ↦ ?_
  subst hz
  have hlen := WilsonLoop.length_square_path_le hj (up h m k j y) hne x ha hb
  refine (norm_Ad_hol_sub_le hV hV' hε _ _).trans ?_
  calc _ ≤ 2 * ((4 * (2 * h + 1) : ℕ) * ε) * D := by
        gcongr
        exact hK x a ha b hb
    _ = _ := by push_cast; ring

end MultiscaleAverages

/-- A block average preserves `𝔤ᶜ` where the transports lie in `G` (Core `eq:block-average`). -/
theorem RelativeAverage.blockAvg_mem_lieC (hG : G.LieInput) {n h : ℕ} [NeZero n] {V : Config N n}
    {y : Site n} (hT : ∀ x, trans V y h x ∈ G.carrier) {l : Form0 N n}
    (hl : ∀ x : Pts h, l (ofs y (offP h x)) ∈ G.lieC) : blockAvg V l y h ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sum_mem fun x _ ↦
    G.Ad_mem_lieC_of_mem_carrier (hT x) (hl x))

/-- A block average is bounded by the supremum of the form on the block where the transports
lie in `G` (Core `eq:block-average`). -/
theorem RelativeAverage.norm_blockAvg_le {n h : ℕ} [NeZero n] {V : Config N n}
    {y : Site n} (hT : ∀ x, trans V y h x ∈ G.carrier) {l : Form0 N n} {D : ℝ}
    (hl : ∀ x : Pts h, ‖l (ofs y (offP h x))‖ ≤ D) : ‖blockAvg V l y h‖ ≤ D := by
  have h₁ := norm_sum_le_of_le (univ : Finset (Pts h)) (f := fun x ↦
    Ad (trans V y h x) (l (ofs y (offP h x)))) (n := fun _ ↦ D) fun x _ ↦ by
      rw [SmallPlaquettes.norm_Ad_unitary G (hT x)]
      exact hl x
  rw [sum_const, card_univ, card_pts, nsmul_eq_mul] at h₁
  rw [blockAvg, norm_smul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h₁

/-- `D^*_U K` has its values in `𝔤ᶜ` at a bond where the links it reads lie in `G`
(Core `def:differences`). -/
theorem Ds2_mem_lieC (hG : G.LieInput) {n : ℕ} {a : ℂ} {U : Config N n} {K : Form2 N n}
    {μ : Fin 4} {x : Site n} (hU : ∀ ν, U ν (x - unit n ν) ∈ G.carrier)
    (hK : ∀ ν, ν ≠ μ → K ν μ x ∈ G.lieC ∧ K ν μ (x - unit n ν) ∈ G.lieC) :
    Ds2 a U K μ x ∈ G.lieC := by
  refine (G.lieCSubmodule hG).sum_mem fun ν _ ↦ ?_
  split_ifs with hν
  · exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (G.Ad_mem_lieC_of_mem_carrier (G.carrier.inv_mem (hU ν)) (hK ν hν).2) (hK ν hν).1)
  · exact (G.lieCSubmodule hG).zero_mem

/-- `D_U ψ` has its values in `𝔤ᶜ` at a bond where the link lies in `G`
(Core `def:differences`). -/
theorem D0_mem_lieC (hG : G.LieInput) {n : ℕ} {a : ℂ} {U : Config N n} {ψ : Form0 N n}
    {μ : Fin 4} {x : Site n} (hU : U μ x ∈ G.carrier) (hψ : ψ x ∈ G.lieC)
    (hψ' : ψ (x + unit n μ) ∈ G.lieC) : D0 a U ψ μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sub_mem (G.Ad_mem_lieC_of_mem_carrier hU hψ') hψ)

namespace WilsonLoop

/-! ### The Hölder quotients on the lattice of the first scale -/

/-- **On the lattice of spacing `a₀` the Hölder quotients are bounded by the suprema**
(Supplement `lem:change-of-base`(iii)): two distinct sites are at the distance at least `a₀`, so
that forms with the suprema `a_j²‖K‖, a_j²‖ψ‖ ≤ M` have quotients at most
`2 (a_j / a₀)^β M`. -/
theorem SecondEntryForms.isOfSizeOn_univ_of_norm_le {S : Scales} {F : SecondEntryForms N S.size}
    {U : Config N S.size} (hU : U.IsGaugeField) {j : ℕ} {β M γ : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hγ : M ≤ γ) (hγ' : 2 * M * ((S.L : ℝ) ^ j) ^ β ≤ γ)
    (hK : ∀ μ ν x, S.spacing j ^ 2 * ‖F.K μ ν x‖ ≤ M)
    (hψ : ∀ x, S.spacing j ^ 2 * ‖F.ψ x‖ ≤ M)
    (hp : ∀ μ x, S.spacing j ^ 3 * ‖F.p μ x‖ ≤ γ) :
    F.IsOfSizeOn U univ univ j β γ := by
  have ha := S.spacing_pos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.L_pos) j
  have key {ι : Type} (cell : ι → Set (Fin 4 → ℤ)) (f : ι → Form0 N S.size)
      (hf : ∀ i x, S.spacing j ^ 2 * ‖f i x‖ ≤ M) :
      HolderBoundOn U univ univ (S.L ^ j) cell f (γ / S.spacing j ^ 2) β := by
    intro i x x' p _ _ _ hd _ _
    have h₁ : ‖Ad (U.hol p) (f i x') - f i x‖ ≤ 2 * M / S.spacing j ^ 2 := by
      rw [le_div_iff₀' (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_isU hU _), mul_add]
      linarith [hf i x, hf i x']
    have hd' : (1 : ℝ) ≤ (d1 x x' : ℝ) ^ β :=
      Real.one_le_rpow (by exact_mod_cast hd) hβ
    refine h₁.trans ?_
    rw [Nat.cast_pow, Real.div_rpow (by positivity) hL.le, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * M * (S.spacing j ^ 2 * ((S.L : ℝ) ^ j) ^ β)
        = (2 * M * ((S.L : ℝ) ^ j) ^ β) * 1 * S.spacing j ^ 2 := by ring
      _ ≤ γ * (d1 x x' : ℝ) ^ β * S.spacing j ^ 2 := by
          gcongr
          exact hM.trans hγ
  exact ⟨fun x _ μ ν _ ↦ (hK μ ν x).trans hγ, key _ _ fun i ↦ hK i.1 i.2,
    fun x _ _ ↦ (hψ x).trans hγ, key _ _ fun _ ↦ hψ, fun b _ _ ↦ hp b.1 b.2⟩

end WilsonLoop

end CoreLean
