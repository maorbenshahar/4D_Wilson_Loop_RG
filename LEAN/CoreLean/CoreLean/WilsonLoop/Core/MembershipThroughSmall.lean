module

public import CoreLean.WilsonLoop.Core.ThirdPairBaseChainNumbers
public import CoreLean.WilsonLoop.Core.ThroughConditionsSmall

/-!
# Smallness for the third pair in a formation

## Main statements

* `AdmissibleConstants.eventually_throughSmall` makes the constants of the base and the
  errors of the operations uniformly small, independently of the length of the formation.
* `MinimiserConstants.exists_eventually_thirdBaseSmall` supplies condition (c) in the
  form used by `Label.IsThirdPairFamily.exists_isChainBase`.

## Implementation notes

The threshold for the data `2a_⋆` is chosen before the coupling. The plaquette constant
of the half configuration is `B₃ a_⋆`. The stage error `T.q s` and the bound for the
three gauge factors in `IsThirdPairFamily` are different numbers. We allow any fixed
multiple of the source for the latter and any fixed multiple of the third error for
the fields of the family.

## References

Core `prop:membership-through`, “The condition (c)”, `eq:through-conditions`,
`lem:through-conditions`, `prop:third-pair-base`, `eq:third-base-smallness`.
-/

@[expose] public section

open Filter Real
open scoped NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ThroughFormation

variable {T : ThroughFormation} {a : AdmissibleConstants} {S : ParameterSystem}
  {ĝ : ℕ → ℝ} {K : ChainConditionNumbers} {Q : ThroughNumbers} {f C₁ a₁ : ℝ} {s r R : ℕ}

/-- On a level after the root, `α_r ≤ t_r` by Core `eq:through-constants`. -/
theorem IsFormation.regularity_le_base (h : T.IsFormation a S ĝ R) (hr : r ≤ R) (hr₀ : r ≠ 0) :
    T.regularity Q S.L r ≤ T.base Q S.L r := by
  rw [base, ite_eq_right hr₀]
  exact le_mul_of_one_le_left (h.regularity_nonneg hr) Q.one_le_Kth

/-- Remove the square root of the depth in the two estimates of Core
`lem:through-conditions`, using `ρ₀ ≤ E ≤ δ ≤ 1`. -/
private theorem error_le {D : ChainLevel} {L M δs δ c y : ℝ} (h : D.IsRegular L)
    (hs : D.IsSmall M δs δ) (hM : 1 ≤ M) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hy : √D.N * y ≤ c * δ * D.ρ₀) : y ≤ c * δ := by
  rcases le_total y 0 with h₀ | h₀
  · exact h₀.trans (by positivity)
  exact (le_mul_of_one_le_left h₀ h.one_le_sqrt).trans (hy.trans
    (mul_le_of_le_one_right (by positivity) ((h.ρ₀_le_source hM).trans (hs.source_le.trans hδ₁))))

/-- **The errors before applying the gain** (Core `eq:through-conditions`).
This uses the operation of level `s` alone. -/
theorem Conditions.errors_le (h : T.Conditions K Q a S ĝ f C₁ a₁ R) (hs : s < R)
    (hs' : T.second s) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hr : (T.level K Q a S ĝ f s).IsRegular S.L)
    (hd : (T.level K Q a S ĝ f s).IsSmall S.M K.δs δ) :
    T.e s ≤ (Q.cm + 3) * δ ∧ T.eb s ≤ 2 * Q.cm * δ ∧ T.q s ≤ δ := by
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hc := Q.cm.coe_nonneg
  refine ⟨(h.third s hs hs').trans (error_le hr hd hM (by positivity) hδ hδ₁
    (hr.sqrt_mul_third_le hd hM hc)), (h.background s hs hs').trans
      (error_le hr hd hM (by positivity) hδ hδ₁ (hr.sqrt_mul_background_le hd hM hc)), ?_⟩
  exact (le_add_of_nonneg_left (add_nonneg hr.ω_nonneg hr.δ_nonneg)).trans
    ((hr.errors_le_source hM).trans hd.source_le)

end ThroughFormation

open ThroughFormation

/-- **Uniform smallness through a formation** (Core `prop:membership-through`).
The first bound holds at every level. The estimates using the sources are needed at
the preceding levels of the second kind, exactly the range of `Conditions.third`. -/
theorem AdmissibleConstants.eventually_throughSmall (a : AdmissibleConstants)
    (ha : a.ChainExponents) (K : ChainConditionNumbers) (hν : K.ν₁ ≤ 1) (Q : ThroughNumbers)
    {L : ℕ} (hL : 1 < L) (M : ℕ) {f C₁ a₁ : ℝ} (hf : 0 < f) (hC₁ : 0 ≤ C₁)
    (ha₁ : a.p₀ + a₁ < a.q₀ + a.r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (T : ThroughFormation) (R : ℕ),
      T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ R →
      (∀ r ≤ R, T.base Q L r + T.form Q L K.ν₁ (T.radius S f) r ≤ η) ∧
      ∀ s < R, T.second s → (T.level K Q a S ĝ f s).source M ≤ η ∧
        T.e s ≤ η ∧ T.eb s ≤ η ∧ T.q s ≤ η := by
  have haε : a.p₀ + throughExponent a a₁ < a.q₀ + a.r := by
    rw [throughExponent, add_max]
    exact max_lt ha₁ (by linarith [ha.q₁_lt])
  obtain ⟨δ, ⟨hδ, hδη⟩, he, hb⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min hη one_pos))).and
    ((eventually_const_mul_le_nhdsGT_zero ((Q.cm : ℝ) + 3) hη).and
      (eventually_const_mul_le_nhdsGT_zero (2 * (Q.cm : ℝ)) hη))).exists
  let c := throughConstant a Q.Kth f C₁
  filter_upwards [a.eventually_throughConditions ha K hν Q hL M hf hC₁ ha₁,
    a.eventually_isSmall ha K hL M hf haε c Q.cm hδ,
    a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((tendsto_couplingThreshold (c * a.A₀)
      (a.p₀ + throughExponent a a₁)).eventually (ge_mem_nhds hη))]
    with γ H Hs Hx Hε S ĝ hS hγ hSL hSM T R hT hC
  subst hSL hSM
  have h := (H hS hγ rfl rfl T R hT hC).1
  constructor
  · intro r hr
    have hn := hT.order_le_k hr
    refine (h r hr).trans ?_
    rw [hS.ε_eq _ hn, mul_assoc, rpow_mul_couplingThreshold (one_pos.trans_le (Hx hS hγ _ hn)),
      mul_couplingThreshold]
    exact Hε hS hγ _ hn
  intro s hs hs'
  have hn := hT.order_le_k hs.le
  have hp : 0 ≤ T.radius S f s := (div_pos (S.α₀_pos _ hn) hf).le
  obtain ⟨hr, hd⟩ := Hs hS hγ rfl rfl (T.P s) (T.n s) hn (hT.depth s hs hs')
    (hT.active s hs hs') _ _ _ 0 0 (hT.base_nonneg hs.le)
    (hT.form_nonneg hs.le K.ν₁_pos.le hp) (hT.q_nonneg s hs hs') (h s hs.le) (hC.stage s hs hs')
  obtain ⟨he', hb', hq⟩ := hC.errors_le hs hs' hδ.le (lt_min_iff.1 hδη).2.le hr hd
  have hdη := (lt_min_iff.1 hδη).1.le
  exact ⟨hd.source_le.trans hdη, he'.trans he, hb'.trans hb, hq.trans hdη⟩

namespace MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {rG : ℝ} {L : ℕ}

/-- **Condition (c) of Core `prop:third-pair-base` through the levels.** Choose a threshold
for `a_⋆`, then a coupling independent of the formation. At an earlier level of the second
kind the field bound `e` and the centre gauge bound `q` may include fixed constants `B`.
The statement includes `L¹⁸ 𝔢ᵇ ≤ 1/512` of `lem:third-gauge-regular`, and allows every
`σ` between zero and the later `τ` as in Core `prop:membership-through`. -/
theorem exists_eventually_thirdBaseSmall (J : MinimiserConstants G rG L)
    (Kd : BackgroundFieldNumbers) {ν : FlowNumbers} (hν : 0 < ν.radius)
    {ε₀ : ℝ} (hε₀ : Kd.Cd' * ε₀ ≤ J.a₁v) (hνε : ν.radius ≤ Kd.Cd * ε₀)
    {cR CR ρ Kt : ℝ} (hcR : 0 < cR) (hCR : 1 ≤ CR) (hρ : 0 < ρ) (hKt : 1 ≤ Kt)
    (a : AdmissibleConstants) (ha : a.ChainExponents) (K : ChainConditionNumbers)
    (hK : K.ν₁ ≤ 1) (Q : ThroughNumbers) (hL : 1 < L) (M : ℕ)
    {f C₁ a₁ B : ℝ} (hf : 0 < f) (hC₁ : 0 ≤ C₁) (ha₁ : a.p₀ + a₁ < a.q₀ + a.r)
    (hB : 0 ≤ B) :
    ∃ d > 0, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M → ∀ (T : ThroughFormation) (R : ℕ),
      T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ R →
      ∀ s r, s < r → r ≤ R → T.second s → 0 ≤ T.eb s →
      ∀ e q σ α₀ ε aStar : ℝ, 0 ≤ e → e ≤ B * T.e s →
        q ≤ B * (T.level K Q a S ĝ f s).source M →
        0 ≤ σ → σ ≤ T.form Q L K.ν₁ (T.radius S f) r →
        α₀ ≤ J.B₃ * aStar → ε ≤ 2 * aStar → aStar ≤ d →
        e ≤ ρ ∧ T.eb s ≤ ρ ∧ α₀ ≤ ρ ∧ q ≤ ρ ∧ T.q s ≤ ρ ∧
        (L : ℝ) ^ 18 * T.eb s ≤ 1 / 512 ∧
        J.IsThirdBaseSmall Kd ν cR CR M ρ Kt
          (T.regularity Q L r + Kt * (T.eb s + e) * T.w s r) σ ε := by
  obtain ⟨θ, hθ, θ', hθ', small⟩ := J.exists_isThirdBaseSmall Kd hν hε₀ hνε
    hcR hCR hρ hKt (zero_lt_one.trans hL)
  have h₃ := J.B₃_pos
  have ht := zero_le_one.trans hKt
  have h512 : (0 : ℝ) < 1 / 512 := by norm_num
  obtain ⟨η, hη, hηρ, hBη, hLη, hMη⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_le_nhds hρ |>.filter_mono nhdsWithin_le_nhds).and
      ((eventually_const_mul_le_nhdsGT_zero B hρ).and
        ((eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 18) h512).and
          (eventually_const_mul_le_nhdsGT_zero (M * (1 + Kt * (1 + B)) + 1) hθ))))).exists
  have hη : 0 < η := hη
  refine ⟨min (ρ / J.B₃) (θ' / 2), by positivity, ?_⟩
  filter_upwards [a.eventually_throughSmall ha K hK Q hL M hf hC₁ ha₁ hη]
    with γ H S ĝ hS hγ hSL hSM T R hT hC s r hs hr hs' hb e q σ α₀ ε aStar
      he he' hq hσ hσ' hα hε hd
  subst hSL hSM
  obtain ⟨htτ, hE⟩ := H hS hγ rfl rfl T R hT hC
  obtain ⟨hsrc, heη, hbη, hqη⟩ := hE s (hs.trans_le hr) hs'
  have hbe := he'.trans (mul_le_mul_of_nonneg_left heη hB)
  have hdρ := (le_div_iff₀' h₃).1 (le_min_iff.1 hd).1
  refine ⟨hbe.trans hBη, hbη.trans hηρ, hα.trans hdρ,
    hq.trans ((mul_le_mul_of_nonneg_left hsrc hB).trans hBη), hqη.trans hηρ,
    (mul_le_mul_of_nonneg_left hbη (by positivity)).trans hLη, ?_⟩
  have hw := hT.w_nonneg _ _ hs hr hs'
  have ha₀ := hT.regularity_nonneg (Q := Q) (L := S.L) hr
  have hp : 0 ≤ T.radius S f r := (div_pos (S.α₀_pos _ (hT.order_le_k hr)) hf).le
  have hαη := (hT.regularity_le_base (Q := Q) hr (by omega)).trans
    ((le_add_of_nonneg_right (hT.form_nonneg hr K.ν₁_pos.le hp)).trans (htτ r hr))
  have hση := hσ'.trans ((le_add_of_nonneg_left (hT.base_nonneg hr)).trans (htτ r hr))
  refine small (Nat.one_le_pow _ _ S.L_pos) (by positivity) hσ ?_
    (hε.trans (by linarith [(le_min_iff.1 hd).2]))
  have hmul := mul_le_of_le_one_right (mul_nonneg ht (add_nonneg hb he))
    (hT.w_le_one _ _ hs hr hs')
  calc
    _ ≤ S.M * (η + Kt * (η + B * η)) + η :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hαη (hmul.trans
        (mul_le_mul_of_nonneg_left (add_le_add hbη hbe) ht))) (Nat.cast_nonneg _)) hση
    _ = (S.M * (1 + Kt * (1 + B)) + 1) * η := by ring
    _ ≤ θ := hMη

end MinimiserConstants

end CoreLean.WilsonLoop
