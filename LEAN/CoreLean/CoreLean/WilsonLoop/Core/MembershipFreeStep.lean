module

public import CoreLean.WilsonLoop.Core.ConstructionFamilies
public import CoreLean.WilsonLoop.Core.ConstructionPairKinds
public import CoreLean.WilsonLoop.Core.MovedPairForms

/-!
# Membership under a step with a nonzero field

## Main statements

* `EvaluationRadii.IsValidForStep` packages the numerical assumptions common to
  Core `prop:membership-step` and `cor:membership-free`.
* `HasExplicitConditions.membership_step` transports `explicitConditions_step` to pairs on
  finite domains, including (E2) for the unchanged gauge field.
* `IsConstructionPair.membership_step` and `IsConstructionFamily.membership_step` give kind
  (iii) with the strict bounds, as in the remark after `prop:membership-step`.

## Implementation notes

Restrict first. The move of the restricted datum and the datum of the moved restriction
agree on the bonds of the domain for the configuration and on the interior bonds for the
second entry. Lie algebra membership of the second entry holds on all bonds.

## References

Core `def:evaluation-pairs`, `eq:step-condition`, `prop:membership-step`, `lem:factor-field`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- The radii of Core `prop:membership-step`, including `eq:step-condition`. The growth
constant is that of `def:admissible`. The two constants in the step condition are
`C₂₂ = 13 + 3 C₈` with `C₈ = 1024 N` and `c₁₃ = 1/(512 √N)`. -/
structure EvaluationRadii.IsValidForStep (R : EvaluationRadii) (β β₀ Cα c : ℝ) (N L : ℕ) :
    Prop where
  le_L : 28 ≤ L
  β_le : β ≤ 1 / 4
  β₀_nonneg : 0 ≤ β₀
  β₀_le : 1 + β₀ ≤ Real.sqrt 2
  one_le_Cα : 1 ≤ Cα
  ρ₀_le : ∀ i, R.ρ₀ i ≤ Cα * R.ρ₁ i
  ρ₂_eq : ∀ i, R.ρ₂ i = c * R.ρ₀ i
  growth₀ : ∀ i g, i < g → R.ρ₀ g ≤ (1 + β₀) * Real.sqrt ((g - i : ℕ) : ℝ) * R.ρ₀ i
  growth₁ : ∀ i g, i < g → R.ρ₁ g ≤ (1 + β₀) * Real.sqrt ((g - i : ℕ) : ℝ) * R.ρ₁ i
  step : (13 + 3 * (1024 * N)) * R.CJ * Cα * c ≤ R.θ * β / 4
  small : ∀ i, (L : ℝ) ^ 2 * (R.ρ₀ i + R.ρ₁ i) ≤ 1 / (512 * Real.sqrt N)

variable {N L : ℕ} {R : EvaluationRadii} {β β₀ Cα c : ℝ}

namespace EvaluationRadii.IsValidForStep

variable (h : R.IsValidForStep β β₀ Cα c N L)
include h

theorem c_pos : 0 < c :=
  pos_of_mul_pos_left (h.ρ₂_eq 0 ▸ R.ρ₂_pos 0) (R.ρ₀_pos 0).le

/-- The numerical input of `explicitConditions_step` from Core `prop:membership-step`. -/
theorem valid (hβ : 0 ≤ β) : (R.toStepRadii β Cα c).IsValid N L := by
  have hs : (1 + β₀) ^ 2 ≤ 2 :=
    (pow_le_pow_left₀ (by linarith [h.β₀_nonneg]) h.β₀_le 2).trans_eq
      (Real.sq_sqrt (by norm_num))
  exact {
    half_le := R.half_le_θ
    lt_one := R.θ_lt_one
    β_nonneg := hβ
    β_le := h.β_le
    one_le_CJ := R.one_le_CJ
    one_le_Cα := h.one_le_Cα
    c_nonneg := h.c_pos.le
    ρ₀_nonneg := fun i ↦ (R.ρ₀_pos i).le
    ρ₁_nonneg := fun i ↦ (R.ρ₁_pos i).le
    growth₀ := radiusGrowth_of_sqrt (fun i ↦ (R.ρ₀_pos i).le) hs h.growth₀
    growth₁ := radiusGrowth_of_sqrt (fun i ↦ (R.ρ₁_pos i).le) hs h.growth₁
    ρ₀_le := h.ρ₀_le
    step := h.step
    small := h.small }

/-- Room for the logarithm and the plaquette estimate of `prop:membership-step`. -/
theorem small_radii [NeZero N] (i : ℕ) :
    Real.sqrt N * R.ρ₀ i ≤ 1 / 512 ∧ R.ρ₀ i + R.ρ₁ i ≤ 1 / 1024 := by
  have hn : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hl : (28 : ℝ) ≤ L := by exact_mod_cast h.le_L
  have hp := add_pos (R.ρ₀_pos i) (R.ρ₁_pos i)
  have h₂ := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ L ^ 2 by nlinarith) hp.le
  have h₃ := (le_div_iff₀ (by positivity)).mp (h.small i)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (N : ℝ))
  constructor
  · linarith only [h₃, h₄, mul_pos (by positivity : 0 < Real.sqrt N) (R.ρ₁_pos i)]
  · linarith only [h₃, h₄, mul_le_mul_of_nonneg_right hn hp.le]

/-- Core `eq:step-condition` implies the smallness required by `lem:factor-field`(ii).
Thus the field of the parent formation admits one further logarithm. -/
theorem factorField [NeZero N] (k : ℕ) : R.IsValidForFactorField β₀ c k where
  β₀_nonneg := h.β₀_nonneg
  c_le := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    have hp : 1024 ≤ (13 + 3 * (1024 * N)) * R.CJ * Cα := by
      calc
        (1024 : ℝ) ≤ 13 + 3 * (1024 * N) := by linarith
        _ ≤ _ := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity)
            (one_le_mul_of_one_le_of_one_le R.one_le_CJ h.one_le_Cα)
    have ht := mul_le_mul_of_nonneg_left h.β_le R.θ_pos.le
    linarith only [mul_le_mul_of_nonneg_right hp h.c_pos.le, h.step, ht, R.θ_lt_one]
  ρ₀_le_one i _ := by linarith [(h.small_radii i).2, R.ρ₁_pos i]
  growth i g hig _ := by simpa only [Nat.cast_sub hig.le] using h.growth₀ i g hig
  ρ₂_eq i _ := h.ρ₂_eq i

end EvaluationRadii.IsValidForStep

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω' Ω : ℕ → Finset (Site C.size)} {n j : ℕ} {Y X : Finset (Site C.size)}
  {q : PairOn N Y} {U : SupportField G Y} {p : PairOn N X}
  {A : Form1 N C.size} {ψ : Form0 N C.size}

/-- **Core `prop:membership-step`** for any pair on `Y`. The shift is measured on `X` in
units of `a_n`. Only (E2) for the restricted gauge field is needed at the target scale. -/
theorem HasExplicitConditions.membership_step
    (h : HasExplicitConditions P Ω' (R.plusBounds P.β (n + 1)) (n + 1) q U)
    (hR : (R.toStepRadii P.β Cα c).IsValid N C.L) (hρ : R.ρ₂ n ≤ c * R.ρ₀ n)
    (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L)
    (hn : n + 1 ≤ C.k) (hj : j ≤ n) (hXY : X ⊆ Y) (hsep : C.IsStepSeparated Ω' n)
    (hΩ0 : Ω 0 = univ) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)
    (hm : (q.restrict hXY).IsMoveBy C P.setting.hG P.βd (R.ρ₂ n) n
      (SupportField.restrict X (U.extend 1)) p A ψ) :
    HasExplicitConditions P Ω (R.scaledBounds P.β j) j p
      (SupportField.restrict X (U.extend 1)) := by
  obtain ⟨_, _, hY⟩ := h
  have hX := hY.restrict hXY hn
  have hq := hX.toConfig_mem_complexified P.setting.hG hComplex
  have hu (b : bondsIn X) : (q.restrict hXY).U b ∈ G.complexified := by
    simpa only [PairOn.toConfig_of_mem _ b.2] using hq b.1.1 b.1.2
  have hA := (hm.isMoveField (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _))
    P.setting.pair (R.ρ₂_pos n).le).mono hρ
  have hs := explicitConditions_step P.setting.hG hComplex P.setting.pair hL
    (show 1 ≤ C.eM by have := C.eM₂_add_two_le; omega) (Nat.le_of_succ_le hn) hj
    (by rw [hsep.zero]; exact Scales.toTorus_univ) (by rw [hΩ0]; exact Scales.toTorus_univ)
    (fun i hi y hy z hz ↦ hsep.sep i hi y hy z (by
      rwa [show Lattices.sp C.seqDom.L C.seqDom.k (i + 1) = C.spacing (i + 1)
        from C.sp_eq_spacing (i + 1)] at hz))
    (fun i hi ↦ Scales.toTorus_mono (hΩ i hi)) subset_rfl hR.half_le hR.lt_one.le
    hR.β_nonneg hR.β_le hR.ρ₀_nonneg hR.ρ₁_nonneg hR.growth₀ hR.growth₁ le_rfl
    hR.one_le_CJ hR.one_le_Cα hR.c_nonneg hR.ρ₀_le (hR.step.trans_eq (sub_zero _).symm)
    hR.small (hX.explicitConditions_seqDom hu) hA.form_mem hA.form hA.fun_mem hA.fun_sup
    hA.fun_holder
  simp only [zero_mul, sub_zero] at hs
  rw [hm.eq]
  have ha := (PairOn.toPairData_move_agree P.setting.hG (q.restrict hXY)
    (SupportField.restrict X (U.extend 1)) Ω Ω' j (n + 1) A ψ).symm.agreeOn
  have hN : 4 * C.seqDom.L ^ j < SequenceAverages.N0 C.seqDom := by
    have hb := C.four_mul_pow_add_two_lt_size (by omega) (hj.trans (Nat.le_of_succ_le hn))
    rw [C.size_eq_N0] at hb
    change 4 * C.L ^ j < _
    omega
  have hp : ∀ μ x, ((q.restrict hXY).move (C.spacing 0) P.setting.hG A ψ).toConfig.cast
      C.size_eq_N0 μ x ∈ G.complexified := by
    intro μ y
    obtain ⟨x, rfl⟩ := Site.cast_surjective C.size_eq_N0 y
    rw [Config.cast_apply_cast]
    apply PairOn.toConfig_mem
    intro b
    rw [PairOn.move_U]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified P.setting.hG _
      (hm.A_mem _ _)) (hu b)
  have he := hs.congr hN ha.Ub ha.J ha.U (fun μ x ↦ hs.real_mem μ x) hp
  exact ⟨_, _, IsLayerPairRep.of_explicitConditions_seqDom (F := ⟨_, _, _⟩) he hE2
    (PairOn.move_J_mem P.setting.hG hX.J_mem hq hm.A_mem hm.ψ_mem)
    (R.nonnegUpTo_scaledBounds P.β_lt_one.le)⟩

variable {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G}
  {o : ℕ∞} {κ : ConstructionKind} {𝔄 : Form1 N C.size}
  (hR : R.IsValidForStep P.β β₀ Cα c N C.L) (hComplex : G.carrier ≤ G.complexified)
  (hj : j ≤ n) (hXY : X ⊆ Y) (hXD : X ∈ D j) (hsep : C.IsStepSeparated Ω' n)
  (hΩ0 : Ω 0 = univ) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
  (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
    ((SupportField.restrict X (U.extend 1)).extend 1).toConfig)

include hR hComplex hj hXD hsep hΩ0 hΩ hE2

private theorem moved_stage (h : IsConstructionPair P D R 𝓚 o κ Ω' (n + 1) Y q U 𝔄)
    (hm : (q.restrict hXY).IsMoveBy C P.setting.hG P.βd (R.ρ₂ n) n
      (SupportField.restrict X (U.extend 1)) p A ψ) :
    IsStage P D R .moved Ω' Ω n j A 𝔄 (movedFormOn (C.spacing 0) X A 𝔄) p
        (SupportField.restrict X (U.extend 1)) ∧
      HasScaledConditions P Ω R .moved j p (SupportField.restrict X (U.extend 1))
        (movedFormOn (C.spacing 0) X A 𝔄) := by
  have he := h.hasExplicitConditions.membership_step (hR.valid P.β_pos.le) (hR.ρ₂_eq n).le
    hComplex hR.le_L h.le_k hj hXY hsep hΩ0 hΩ hE2 hm
  have hlog := h.isLogMoveField_movedFormOn_of_isValidForFactorField (hR.factorField C.k)
    (hYX := hXY) (.moved hm)
  exact ⟨⟨⟨hj, hΩ, hXD, he.plusBounds_of_scaledBounds⟩, hlog, nofun⟩, he, nofun⟩

/-- **The remark after Core `prop:membership-step`**. The move has kind (iii) in
`𝔈_j(X; θρ)`, with the parent's chain order and the logarithm of the product. -/
theorem IsConstructionPair.membership_step (h : IsConstructionPair P D R 𝓚 o κ Ω' (n + 1) Y q U 𝔄)
    (hm : (q.restrict hXY).IsMoveBy C P.setting.hG P.βd (R.ρ₂ n) n
      (SupportField.restrict X (U.extend 1)) p A ψ) :
    IsConstructionPair P D R 𝓚 o .moved Ω j X p (SupportField.restrict X (U.extend 1))
        (movedFormOn (C.spacing 0) X A 𝔄) ∧
      HasScaledConditions P Ω R .moved j p (SupportField.restrict X (U.extend 1))
        (movedFormOn (C.spacing 0) X A 𝔄) := by
  obtain ⟨hs, he⟩ := moved_stage hR hComplex hj hXY hXD hsep hΩ0 hΩ hE2 h hm
  exact ⟨.step A ψ h hXY (.moved hm) hs, he⟩

/-- **Core `prop:membership-step` along a formation** (`def:evaluation-pairs`(iii)).
The five bounds are required throughout the family. The real point of the formation
restricts to `X` and the logarithm varies holomorphically. -/
theorem IsConstructionFamily.membership_step {ι : Type*} [Finite ι] {F : FormationDomain ι}
    {𝓡 : 𝓚.RealRoots} {φ : (ι → ℂ) → PairOn N Y} {χ : (ι → ℂ) → PairOn N X}
    {B H : (ι → ℂ) → Form1 N C.size} {f : (ι → ℂ) → Form0 N C.size}
    (h : IsConstructionFamily P D R 𝓡 F o κ Ω' (n + 1) Y φ U B q)
    (hH : IsForm1Family G F H) (hf : IsForm0Family G F f)
    (hm : ∀ z ∈ F, ((φ z).restrict hXY).IsMoveBy C P.setting.hG P.βd (R.ρ₂ n) n
      (SupportField.restrict X (U.extend 1)) (χ z) (H z) (f z)) :
    IsConstructionFamily P D R 𝓡 F o .moved Ω j X χ (SupportField.restrict X (U.extend 1))
        (fun z ↦ movedFormOn (C.spacing 0) X (H z) (B z)) (q.restrict hXY) ∧
      ∀ z ∈ F, HasScaledConditions P Ω R .moved j (χ z) (SupportField.restrict X (U.extend 1))
        (movedFormOn (C.spacing 0) X (H z) (B z)) := by
  have hs z hz := moved_stage hR hComplex hj hXY hXD hsep hΩ0 hΩ hE2
    (h.isConstructionPair hz) (hm z hz)
  refine ⟨.step H f h hXY hH hf ?_ nofun (fun z hz ↦ .moved (hm z hz))
    (fun z hz ↦ (hs z hz).1), fun z hz ↦ (hs z hz).2⟩
  refine isForm1Family_movedFormOn P.setting.hG (C.spacing_pos 0) hH h.isForm1Family
    fun z hz b hb ↦ ?_
  have hp := h.isConstructionPair hz
  have hF := hR.factorField C.k
  have ha := ((hm z hz).size.isFieldOfSize.spacing_zero_mul_norm_le b hb).trans
    (hF.ρ₂_le (Nat.le_of_succ_le hp.le_k))
  exact (add_le_add ha (hp.spacing_zero_mul_norm_moveField_le hF b (bondsIn_mono hXY hb))).trans_lt
    (by norm_num)

end CoreLean.WilsonLoop
