module

public import CoreLean.WilsonLoop.Core.ThroughAssemblyGauge

/-!
# Membership through the operations of a formation

## Main statements

* `OperationData` collects the data of an operation after the base is available.
* `exists_membership_through_operations` constructs the bases and propagates
  the explicit conditions, using the same constants throughout the formation.

## Implementation notes

The output of `prop:membership-moves` is required at the current level only.
The earlier applications, changes of frame and differentiated products are
recovered from the induction hypothesis. No product or lower base is input.

## References

Core `prop:membership-through`, `eq:through-conditions`, `eq:through-field`,
`eq:through-constants`, `prop:membership-moves`, `prop:third-pair-base`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation.Geometry

open Blocks LatticeKappa SmallFieldBlocks SupportField Transports

variable {N R : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {S : ParameterSystem} {𝔫 : StageNumbers S.toCubeSystem G} {T : ThroughFormation}
  {D : T.Geometry 𝔫.toBoundaryParams R} {s r : Fin (R + 1)} {ν : FlowNumbers}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A Aℝ : Set E}
  {O : ∀ i, D.Operation E i} {g : ∀ i, (D.level i).Grids}
  {H : Constants 𝔫.toBoundaryParams ν} {Q : ThroughNumbers} {ρ : EvaluationRadii}

local notation "𝔟" => StageNumbers.toBoundaryParams 𝔫
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {a : AdmissibleConstants} {K : ChainConditionNumbers} {ĝ : ℕ → ℝ}
  {f C₁ a₁ K₀ Ksrc B₀ Klink Cfl Ktp d Kt B dStar δ : ℝ}
  {P : PairSpaceParams N S.toCubeSystem G} {J : Fin (R + 1) → E → Form1 N S.size}

/-- The part of `τ_r` involving the root, the resets and the radius,
Core `eq:through-constants`. -/
def fieldSum (T : ThroughFormation) (v : ℝ) (ρ : ℕ → ℝ) (r : ℕ) : ℝ :=
  max (T.τ₀ r) (T.maxBelow r (fun j ↦ T.e j * T.w j r)) + v * ρ r

/-- One operation in Core `prop:membership-through`. The last level only
uses `moves`. The remaining data belong to a passage with a successor. -/
structure OperationData (D : T.Geometry 𝔫.toBoundaryParams R)
    (g : ∀ i, (D.level i).Grids) (O : ∀ i, D.Operation E i)
    (J : Fin (R + 1) → E → Form1 N S.size) (s : Fin (R + 1))
    (H : Constants 𝔫.toBoundaryParams ν) (A Aℝ : Set E)
    (P : PairSpaceParams N S.toCubeSystem G) (ρ : EvaluationRadii)
    (a : AdmissibleConstants) (ĝ : ℕ → ℝ) (K : ChainConditionNumbers) (Q : ThroughNumbers)
    (f C₁ a₁ Ksrc B₀ Klink Cfl Ktp d Kt B dStar : ℝ) where
  /-- Core `prop:membership-moves`, at this operation and all its reading domains. -/
  moves : (O s).Moves P ρ K.ν₁ Ksrc
  /-- Core `eq:through-field`, the target bound at a successor. -/
  σ : ℝ
  /-- Core `prop:chain-excess` and `eq:third-smallness`, before visiting the next level. -/
  links : s.val < R → ∀ p ∈ A, ∃ L : LinkAt (g s) ν Klink Cfl (O s) (J s p),
    Cfl * (Klink * L.ϑ₆) ≤ 1 / 256
  /-- Core `eq:through-product`, the logarithm representative before the gauge change. -/
  frame : s.val < R → ∀ p ∈ A, (O s).frame p = movedForm (S.spacing 0) (J s p) ((O s).F p)
  /-- Core `eq:through-conditions` and `def:chain-pair`, on the extended prefix. -/
  next : ∀ r : Fin (R + 1), s.val + 1 = r.val →
    T.Conditions K Q a S ĝ f C₁ a₁ r ∧ D.Domains r (g r)
  /-- Core `eq:through-field` and `eq:through-constants`, scalar comparisons. -/
  numbers : ∀ r : Fin (R + 1), s.val + 1 = r.val →
    0 ≤ σ ∧ σ ≤ T.form Q S.L K.ν₁ (T.radius S f) r ∧
    T.fieldBound S.L Ktp (factorConst S.L ν Cfl Klink) K.ν₁ ρ.ρ₀ r ≤ σ
  /-- Core `lem:frame-base` and `lem:local-reference`, restriction of the third link. -/
  first : ∀ r : Fin (R + 1), s.val + 1 = r.val → ¬ T.second s →
    (O r).U = (O s).U ∧ (O r).F = (O s).frame ∧
      T.regularity Q S.L r ≤ H.cR ∧
      T.regularity Q S.L r ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * S.M)) ∧
      Nonempty (FrameInput (D := D) (s := s) H r A Aℝ (O s).U (O s).F (J s)
        (T.regularity Q S.L r) σ (T.form Q S.L K.ν₁ (T.radius S f) r))
  /-- Core `prop:third-pair`, `lem:third-exists` and `eq:third-smallness`. -/
  second : ∀ r : Fin (R + 1), s.val + 1 = r.val → T.second s →
    ∃ W : ThirdInput H Q (g s) A Aℝ O r (T.level K Q a S ĝ f s) B₀ Kt B dStar
        (fieldSum T K.ν₁ (T.radius S f) r) σ,
      W.Z.e ≤ B₀ * T.e s ∧ W.Z.Z.bound * W.Z.Z.radius ≤ d

local notation "DataAt" => OperationData D g O J
local notation "DataFor" i:max =>
  DataAt i H A Aℝ P ρ a ĝ K Q f C₁ a₁ Ksrc B₀ Klink Cfl Ktp d Kt B dStar

/-- At the terminal operation, `prop:membership-moves` suffices. In particular
there is no link-family or domain hypothesis past the end of the formation. -/
theorem OperationData.terminal (hs : s.val = R) (hm : (O s).Moves P ρ K.ν₁ Ksrc) :
    Nonempty (DataFor s) := by
  refine ⟨⟨hm, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals intros; omega

private theorem product_of_prefix (hs : s.val + 1 = r.val)
    (data : ∀ i < r, DataFor i) (W : DataFor s)
    (ho : StrictAnti fun i : Fin (R + 1) ↦ T.n i)
    (root : D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F H.multiplier P ρ
      (fun i ↦ (O i).background))
    (hρ : ρ.IsValidForBaseCurrent P.β S.L S.k) (hm : MonotoneOn ρ.ρ₀ (Set.Iic S.k))
    (hk : 0 ≤ Ktp) (reset : ResetBound N B₀ Ktp δ)
    (he : ∀ i < r.val, T.second i → B₀ * T.e i ≤ δ)
    (hσ : W.σ / 2 ≤ linkProductRadius) :
    ∀ p ∈ A, ∀ x a b, D.Test r x a b → ¬ D.ResetsAt s x →
      Nonempty (ProductAt O ρ K.ν₁ r (O s).U.toConfig ((O s).frame p) a b
        ((1 + ν.βd) / 2) x W.σ) := by
  intro p hp x a b h hn
  have hr : T.n r ≤ S.k := (D.level r).term.ord_le
  refine h.product (J := J) (g := g) hp hs hn ho root ?_ ?_ ?_
    ⟨reset, hk, fun i j hij hj ↦ hρ.growth₀ i j hij (by exact_mod_cast hj),
      fun _ hi ↦ hm (hi.trans hr) hr hi, (W.numbers r hs).2.2, hσ⟩
  · intro i hi
    obtain ⟨L, -⟩ := (data i hi).links (by omega) p hp
    exact ⟨L⟩
  · exact fun i hi ↦ (data i hi).frame (by omega) p hp
  · intro i j hij hi
    have hir : i < r := by omega
    have c := data i hir
    refine ⟨fun ht ↦ ⟨(c.first j hij ht).1, (c.first j hij ht).2.1⟩, fun ht ↦ ?_⟩
    obtain ⟨Z, hz, -⟩ := c.second j hij ht
    exact ⟨Z.Z, hz.trans (he i hir ht), hz⟩

/-- **Core `prop:membership-through`, from operation data.** For fixed
minimiser and flow constants the thresholds precede the formation. The
coefficient `B₀` bounds the third error in units of the error at that level
and the gauge radius in units of the source. The numerical conditions for
a successor are used only once its predecessor has a base. -/
theorem exists_membership_through_operations (G : GaugeGroup N) [CompactSpace G.carrier]
    {rG : ℝ} (hr : G.IsLogRadius rG) {L : ℕ} (hL : 1 < L) (M : ℕ)
    (hB₀ : 0 < B₀) :
    ∃ d Kt B Ktp : ℝ, 0 < d ∧ 1 ≤ Kt ∧ 0 < B ∧ 0 < Ktp ∧
    ∀ (J₀ : MinimiserConstants G rG L) (Kd : BackgroundFieldNumbers)
      {ν : FlowNumbers} {ε₀ cR CR : ℝ} {Q : ThroughNumbers},
    0 < ν.radius → Kd.Cd' * ε₀ ≤ J₀.a₁v → ν.radius ≤ Kd.Cd * ε₀ →
    0 < cR → 1 ≤ CR → ν.a₀v ≤ d → ν.bound * ν.radius ≤ d →
    a.ChainExponents → K.ν₁ ≤ 1 → 3 / 2 ≤ Q.Kth → 0 < f → 0 ≤ C₁ →
    a.p₀ + a₁ < a.q₀ + a.r → 1 ≤ K₀ →
    ∃ dStar > 0,
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
    ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {𝔫 : StageNumbers S.toCubeSystem G} {T : ThroughFormation} {R : ℕ}
      (D : T.Geometry 𝔫.toBoundaryParams R) (g : ∀ i, (D.level i).Grids)
      (O : ∀ i, D.Operation E i) (J : Fin (R + 1) → E → Form1 N S.size)
      (H : Constants 𝔫.toBoundaryParams ν) {A Aℝ : Set E}
      (P : PairSpaceParams N S.toCubeSystem G) (ρ : EvaluationRadii) (Ksrc Klink Cfl : ℝ),
      𝔫.cubeTest.r = rG → HEq H.J J₀ → H.Kd = Kd → H.cR = cR → H.CR = CR →
      ρ.IsValidForBaseCurrent P.β S.L S.k → MonotoneOn ρ.ρ₀ (Set.Iic S.k) →
      A.Nonempty →
      (10 * (S.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (S.L : ℝ) ^ 36 * (1 + Q.C₈)) →
      H.CR ≤ Q.Kth → T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ 0 →
      T.t₁ ≤ K₀ * T.radius S f 0 →
      (∀ r ≤ R, T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤ K₀ * T.radius S f r) →
      D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F H.multiplier P ρ (fun s ↦ (O s).background) →
      (∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ →
        Nonempty (OperationData D g O J s H A Aℝ P ρ a ĝ K Q f C₁ a₁ Ksrc B₀ Klink Cfl
          Ktp d Kt B dStar)) →
      ∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ ∧
        (O s).Moves P ρ K.ν₁ Ksrc := by
  obtain ⟨d, Kt, B, δ, hd, ht, hB, hδ, pass⟩ := exists_second_baseForm (E := E) G hr L
  obtain ⟨Ktp, hKtp, δr, hδr, reset⟩ := exists_reset N B₀ hB₀
  refine ⟨d, Kt, B, Ktp, hd, ht, hB, hKtp, ?_⟩
  intro J₀ Kd ν ε₀ cR CR Q hν hε hνε hcR hCR₀ hd₀ hd₁ ha hK hQ hf hC₁ ha₁ hK₀
  obtain ⟨dStar, hStar, small⟩ := J₀.exists_eventually_thirdBaseSmall Kd hν hε hνε
    hcR hCR₀ hd ht a ha K hK Q hL M hf hC₁ ha₁ hB₀.le
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨η, ⟨hη, hη'⟩, heη, hbη⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 256)
      linkProductRadius_pos))).and
      ((eventually_const_mul_le_nhdsGT_zero B₀ (lt_min hδr (lt_min hδ
        (by positivity : (0 : ℝ) < 1 / (10240 * Real.sqrt N))))).and
        (eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 16)
          (by positivity : (0 : ℝ) < 1 / (48 * Real.sqrt N))))).exists
  refine ⟨dStar, hStar, ?_⟩
  filter_upwards [a.eventually_throughConditions ha K hK Q hL M hf hC₁ ha₁,
    a.eventually_throughSmall ha K hK Q hL M hf hC₁ ha₁ hη, small]
    with γ bounds errors hsml S ĝ hS hγ hSL hSM 𝔫 T R D g O J H A Aℝ P ρ Ksrc Klink Cfl
      hrG hJ hKd hRc hRC hρ hmono hA h₈ hCR hT h₀ ht₁ hdata root input s
  subst L M rG Kd cR CR
  have hJ' : H.J = J₀ := eq_of_heq hJ
  subst J₀
  have op (i) (h : D.AtLevel i (g i) H A Aℝ (O i) P ρ a S ĝ K Q f C₁ a₁ K₀) :=
    Classical.choice (input i h)
  have moves (i) (h : D.AtLevel i (g i) H A Aℝ (O i) P ρ a S ĝ K Q f C₁ a₁ K₀) :=
    (op i h).moves
  have ho : StrictAnti fun j : Fin (R + 1) ↦ T.n j :=
    fun _ j hj ↦ hT.order_lt _ _ hj (Nat.le_of_lt_succ j.isLt)
  have hk : 0 ≤ H.multiplier := by unfold Constants.multiplier; positivity
  have hnum (s : Fin (R + 1)) (hc : T.Conditions K Q a S ĝ f C₁ a₁ s) :=
    bounds hS hγ rfl rfl T s (hT.mono (Nat.le_of_lt_succ s.isLt)) hc
  have finish (s : Fin (R + 1)) (hc : T.Conditions K Q a S ĝ f C₁ a₁ s)
      (hb : D.BaseAt s (g s) ν A Aℝ (O s).U (O s).F H.multiplier (T.base Q S.L s)
        (T.form Q S.L K.ν₁ (T.radius S f) s)) (hl : D.Later Q P ρ s (O s).U) :
      D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ := by
    obtain ⟨h, h'⟩ := hnum s hc
    exact ⟨hc, hb, hl, h _ le_rfl, (h' _ hK₀ ht₁ (fun j hj ↦ hdata j
      (hj.trans (Nat.le_of_lt_succ s.isLt)))).2.2 hQ _ le_rfl⟩
  suffices h : D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ from ⟨h, moves s h⟩
  suffices h : ∀ j ≤ s, D.AtLevel j (g j) H A Aℝ (O j) P ρ a S ĝ K Q f C₁ a₁ K₀ from
    h s le_rfl
  induction s using Fin.induction with
  | zero =>
    intro j hj
    obtain rfl := (Fin.zero_le j).antisymm hj
    refine finish 0 h₀ (base_mono (D := D) (r := 0) (g := g 0) root.root hk le_rfl ?_) ?_
    · have hp : 0 ≤ T.radius S f 0 := (div_pos (S.α₀_pos _ hT.order_le) hf).le
      have ht₀ := hT.τ₀_nonneg 0 (Nat.zero_le _)
      exact (le_mul_of_one_le_left ht₀ Q.one_le_Kth).trans
        (mul_le_mul_of_nonneg_left (((le_max_left _ _).trans (le_add_of_nonneg_left
          hT.t₁_nonneg)).trans (le_add_of_nonneg_right (mul_nonneg K.ν₁_pos.le hp)))
          (zero_le_one.trans Q.one_le_Kth))
    · exact fun j _ ↦ ⟨(root.regular j).mono Subset.rfl (le_max_left _ _), root.gauges j⟩
  | succ i hprev =>
    intro j hj
    rcases hj.lt_or_eq with h | rfl
    · exact hprev j (Nat.le_of_lt_succ h)
    have ih := hprev i.castSucc le_rfl
    have hs : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have data (j : Fin (R + 1)) (hj : j < i.succ) := op j (hprev j (Nat.le_of_lt_succ hj))
    have hm (j : Fin (R + 1)) (hj : j < i.succ) := (data j hj).moves
    let W := op i.castSucc ih
    obtain ⟨hc, hy⟩ := W.next i.succ rfl
    obtain ⟨hσ, hσ', -⟩ := W.numbers i.succ rfl
    have hr' := Nat.le_of_lt_succ i.succ.isLt
    have hα := hT.regularity_nonneg (Q := Q) (L := S.L) hr'
    have hT' := hT.mono hr'
    obtain ⟨hfη, herr⟩ := errors hS hγ rfl rfl T _ hT' hc
    have hτ (j) (hj : j ≤ i.succ.val) :
        T.form Q S.L K.ν₁ (T.radius S f) j ≤ η :=
      (le_add_of_nonneg_left (hT'.base_nonneg hj)).trans (hfη j hj)
    have hσr := hσ'.trans (hτ _ le_rfl)
    have he (j) (hj : j < i.succ.val) (hj' : T.second j) :=
      (mul_le_mul_of_nonneg_left (herr j hj hj').2.1 hB₀.le).trans heη
    have prod := product_of_prefix (s := i.castSucc) (r := i.succ) rfl data W ho root hρ hmono
      hKtp.le reset (fun j hj hj' ↦ (he j hj hj').trans (min_le_left ..))
      ((half_le_self hσ).trans (hσr.trans (hη'.le.trans (min_le_right ..))))
    by_cases hkind : T.second i.castSucc
    · obtain ⟨Z, heZ, hcent⟩ := W.second i.succ rfl hkind
      obtain ⟨p, hp⟩ := hA
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hO, -⟩ :=
        Z.Z.family.exists_isThirdPairOperation p hp
      have hb := hO.background_nonneg
      have hδe := (heZ.trans (he _ hs hkind)).trans (min_le_right ..)
      have hbg := (mul_le_mul_of_nonneg_left (herr _ hs hkind).2.2.1
        (by positivity : 0 ≤ (S.L : ℝ) ^ 16)).trans hbη
      obtain ⟨Z'⟩ := Z.step ⟨p, hp⟩ hcent (hδe.trans (min_le_left ..))
        (hδe.trans (min_le_right ..)) hbg hσ (by
          intro q hq
          obtain ⟨h₁, h₂, h₃, h₄, -, -, h₅⟩ := hsml hS hγ rfl rfl T _ hT' hc
            i.castSucc i.succ hs le_rfl hkind hb _ _ _ _ _ _ hO.bound_nonneg heZ hq hσ hσ'
            Z.half Z.data_le Z.small
          exact ⟨h₁, h₂, h₃, h₄, h₅⟩) prod
      obtain ⟨⟨hchain, -⟩, hl⟩ := pass (D := D) (g := g) H rfl rfl hd₀ hd₁ ⟨p, hp⟩ h₈ hs hkind
        ho hα (hT.α'_nonneg _ _ hs hr' hkind) hb (hT.w_nonneg _ _ hs hr' hkind)
        hy root ih.later K.ν₁_pos.le hm Z'
      unfold fieldSum at hchain
      rw [← add_assoc] at hchain
      exact finish _ hc hchain hl
    obtain ⟨he, hF, hαc, hαM, ⟨w⟩⟩ := W.first i.succ rfl hkind
    have hframe := w.frame (g := g) hs hkind hy ih.chain (ih.later _ hs.le).1 hα hαc hαM
      hσ K.ν₁_pos.le ho hm (B := (O i.castSucc).frame) (by
        intro p hp c hc
        have hi : i.castSucc.val < R := i.isLt
        obtain ⟨L, hl⟩ := W.links hi p hp
        exact (L.incoming (g := g) (O := O) ih.chain hp
          ((hτ _ hs.le).trans (hη'.le.trans (min_le_left ..))) hl (W.frame hi p hp) c
          (bondsIn_mono (subset_thirdSetting_of_first (D := D) hs hkind) hc)).2)
      (fun p hp x a b h ↦ prod p hp x a b h (fun hr ↦ hkind hr.1))
    apply finish _ hc
    · rw [he, hF]
      exact first_base (g := g) H hs hy ih.chain (ih.later _ hs.le).1 hα hαc hαM
        (by rw [base, ite_eq_right (by simp)]; exact mul_le_mul_of_nonneg_right hCR hα) hframe
    · rw [he]
      exact fun j hj ↦ ih.later j (hs.le.trans hj)

end CoreLean.WilsonLoop.ThroughFormation.Geometry
