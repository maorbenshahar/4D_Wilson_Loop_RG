module

public import CoreLean.WilsonLoop.Core.MembershipThroughLinks
public import CoreLean.WilsonLoop.Core.MembershipThroughRegular
public import CoreLean.WilsonLoop.Core.MembershipThroughSmall
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChain

/-!
# Induction through the treated components

## Main statements

* `Geometry.first_base` passes to the next chain by restriction at a level of the first kind.
* `Geometry.exists_membership_through` propagates the bases, regularity and the layer gauges
  through a formation, given the local estimates at each operation.

## Implementation notes

The fields are represented by extensions to the lattice. At a level of the first kind
keep the extension of the gauge field. At a level of the second kind use the extension
given by the axial gauge of the next sequence. For a shared boundary use the continued
form of `ThirdStep`. The original `Third` is a special case.
The analytic inputs on the frame are separate from the
conclusions of the two results about membership and the root.

## References

Core `prop:membership-through`, `eq:through-constants`, `def:chain-base`, `lem:frame-base`,
`prop:third-pair-base`, `prop:membership-moves`, `cor:through-layers`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation.Geometry

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports SupportField DomainSeq

variable {N R : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {𝔟 : BoundaryParams C G} {T : ThroughFormation} {D : T.Geometry 𝔟 R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s r : Fin (R + 1)}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The conditions on the domains of the lower order operation in `prop:third-pair-base`. -/
structure Domains (D : T.Geometry 𝔟 R) (r : Fin (R + 1)) (g : (D.level r).Grids) : Prop where
  large : C.L ≤ C.R (T.n r)
  positive : 1 ≤ (T.P r).oldOrder (T.n r)
  lower : (T.P r).oldOrder (T.n r) < T.n r
  first : (D.level r).term.IsConfigDomain (D.level r).components g.first
  second : (D.level r).term.IsConfigDomain (D.level r).components g.second
  third : Cubes.IsConn g.third

omit [NeZero N] [CompactSpace G.carrier] in
theorem collars {g : (D.level r).Grids} :
    (D.level r).term.HasChainCollars 𝔟
      ((C.pi (T.n r) (D.level r).term.ord_le).unionSites g.first)
      ((C.pi (T.n r) (D.level r).term.ord_le).unionSites g.second)
      ((C.pi (T.n r) (D.level r).term.ord_le).unionSites g.third) (D.level r).Y := by
  rw [g.first_eq, g.second_eq, g.third_eq]
  exact (D.level r).collars

/-- The constants used in the two passages to a lower order. -/
structure Constants (𝔟 : BoundaryParams C G) (ν : FlowNumbers) where
  J : MinimiserConstants G 𝔟.r C.L
  Kd : BackgroundFieldNumbers
  cR : ℝ
  CR : ℝ
  B₄ : ℝ → ℝ
  minimiser : 𝔟.IsOfMinimiser J
  orbit : J.IsMinimalOrbit 𝔟.hr 𝔟.hG
  support : HasSupportMovedMinimiser J 𝔟.hr 𝔟.hG Kd
  reference : J.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR
  one_le : 1 ≤ CR
  boxes : J.HasRootBoxGauges 𝔟.hG B₄
  exponent : ν.βd ∈ Set.Ioo (-1 : ℝ) 1
  radius₀ : ν.a₀v = J.a₀v
  radius₁ : ν.a₁v = J.a₁v
  bound : ν.bound = Kd.B₆

variable {ν : FlowNumbers} {A Aℝ : Set E} {U : GField G C.size} {F : E → Form1 N C.size}
  {g : ∀ i, (D.level i).Grids} {Q : ThroughNumbers} {KΛ t τ : ℝ}

/-- Multiplier for the boxes in `def:chain-base`. -/
def Constants.multiplier (H : Constants 𝔟 ν) :=
  216 * max 1 (H.B₄ ((1 + ν.βd) / 2) / H.J.B₃)

/-- Increase the two constants of a base. -/
theorem base_mono {g : (D.level r).Grids} {t' τ' : ℝ}
    (h : D.BaseAt r g ν A Aℝ U F KΛ t τ) (hk : 0 ≤ KΛ) (ht : t ≤ t') (hτ : τ ≤ τ') :
    D.BaseAt r g ν A Aℝ U F KΛ t' τ' :=
  { h with
    boxes := fun X hX hXY ↦ (h.boxes X hX hXY).imp fun _ H ↦ ⟨H.1.trans (by gcongr), H.2⟩
    first := { h.first.mono hτ with reference := h.first.reference.mono ht }
    second := { h.second.mono hτ with reference := h.second.reference.mono ht }
    third := { h.third.mono hτ with reference := h.third.reference.mono ht } }

/-- The field and minimiser estimates needed from `lem:frame-base` and `eq:through-field`
for the restriction of the frame. The unit norm is tested throughout each setting's
ambient set, including its extra sites as in `IsChainBaseAt`. -/
structure Frame (D : T.Geometry 𝔟 R) (r : Fin (R + 1)) (ν : FlowNumbers)
    (A Aℝ : Set E) (U : GField G C.size) (F : E → Form1 N C.size) (τ : ℝ) : Prop where
  form_mem : ∀ p ∈ A, ∀ c ∈ bondsIn (D.level r).Y, F p c.1 c.2 ∈ G.lieC
  real : ∀ p ∈ Aℝ, ∀ c ∈ bondsIn (D.level r).Y,
    expMul (C.spacing 0 : ℂ) (F p) U.toConfig c.1 c.2 ∈ G.carrier
  estimates : ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 →
    𝔖.HasBaseGauges 𝔟.hr 𝔟.hG ν A Aℝ U F τ ∧
      ∀ p ∈ A, ∀ x ∈ 𝔖.X, unitNorm U.toConfig (F p) (𝔖.D.spacingAt x) x ≤ τ

/-- **Restriction at a level of the first kind.** Axiality restricts by `eq:nested-layers`.
Obtain the new reference fields and boxes from the regularity in the later units. -/
theorem first_base (H : Constants 𝔟 ν) (hs : s < r) (hd : D.Domains r (g r))
    {F' : E → Form1 N C.size} {α t' τ' : ℝ}
    (h : D.BaseAt s (g s) ν A Aℝ U F H.multiplier t τ)
    (hU : IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r) α U.toConfig)
    (hα : 0 ≤ α) (hc : α ≤ H.cR)
    (hM : α ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * C.M)))
    (ht : H.CR * α ≤ t') (hf : D.Frame r ν A Aℝ U F' τ') :
    D.BaseAt r (g r) ν A Aℝ U F' H.multiplier t' τ' := by
  have hβ := H.exponent
  have hh := (D.level r).smallOld.isReferenceField_and_exists_isBoxFrame_gauge
    (β := (1 + ν.βd) / 2) D.large H.minimiser H.reference H.boxes hd.large
    (by linarith [hβ.1]) (by linarith [hβ.2]) hd.positive hd.lower hd.first hd.second hd.third
    (collars (g := g r)) hU hα hc hM 1
  rw [GField.gauge_one] at hh
  obtain ⟨⟨h₁, h₂, h₃⟩, hb⟩ := hh
  have hat (𝔖) (hS : (D.level r).IsSetting D.large 𝔖)
      (href : IsReferenceField 𝔖 𝔟.hG (H.CR * α) (restrict 𝔖.X U)) :
      𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν A Aℝ U F' t' τ' :=
    ⟨href.mono ht, (hf.estimates 𝔖 hS).1, (hf.estimates 𝔖 hS).2⟩
  refine ⟨hf.form_mem, hf.real, ?_, ?_, hat _ ?_ h₁, hat _ ?_ h₂, hat _ ?_ h₃⟩
  · intro x hx m hm
    have hx' := D.Y_subset_X hs hx
    exact h.axial x ((D.level s).Y₃_subset ((D.level s).X_subset_Y₃ hx')) m
      (hm.trans_le ((D.m_le_o hs hx).trans ((D.level s).o_le_m D.large x)))
  · intro X hX hXY
    obtain ⟨k, hk, hw⟩ := hb X hX hXY
    have hk₀ : 0 ≤ H.multiplier := by unfold Constants.multiplier; positivity
    exact ⟨k, hk.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hα H.one_le).trans ht) (mul_nonneg hk₀ (Nat.cast_nonneg _))), hw⟩
  · rw [(g r).third_eq]
    exact Or.inl rfl
  · rw [(g r).second_eq]
    exact Or.inr (.inl rfl)
  · rw [(g r).first_eq]
    exact Or.inr (.inr rfl)

variable {P : PairSpaceParams N C G} {ρ : EvaluationRadii}

omit [CompactSpace G.carrier] in
/-- At a strict drop of order the explicit conditions give (E2) with the smaller radii
even after the change to axial gauge. -/
theorem MembershipMoves.layerGauges {p : PairOn N (D.level s).Y₁} {v K M : ℝ}
    {f f' e : Site C.size → ℝ} (h : D.MembershipMoves s P ρ v K M p U f f' e)
    (hs : s < r) (hn : T.n r < T.n s) (u : Site C.size → G.carrier) :
    D.LayerGaugesAt P ρ r (U.gauge u) := by
  have he := h.explicit r hs.le
  rw [EvaluationRadii.chainBounds, ite_eq_left ((D.level r).scale_le.trans_lt hn)] at he
  obtain ⟨_, _, ha⟩ := he.gauge ((D.level r).scale_le.trans (D.level r).term.ord_le) u
  unfold LayerGaugesAt
  rw [restrict_gauge]
  exact ha.toHasLayerGauges

/-- The incoming fields and the objects of `prop:membership-moves` at one level. -/
structure Operation (D : T.Geometry 𝔟 R) (E : Type*) (s : Fin (R + 1)) where
  U : GField G C.size
  F : E → Form1 N C.size
  frame : E → Form1 N C.size
  background : Config N C.size
  pair : PairOn N (D.level s).Y₁
  third : GField G C.size
  source : Site C.size → ℝ
  nearSource : Site C.size → ℝ
  excess : Site C.size → ℝ
  sourceBound : ℝ

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  {K : ChainConditionNumbers} {f C₁ a₁ K₀ : ℝ}

/-- The local conclusion of `prop:membership-moves`, before the change to the axial gauge. -/
abbrev Operation.Moves (O : D.Operation E s) (P : PairSpaceParams N C G)
    (ρ : EvaluationRadii) (v K : ℝ) :=
  D.MembershipMoves s P ρ v K O.sourceBound O.pair O.third O.source O.nearSource O.excess

/-- A local representation of the frame by `eq:through-product`. The enumeration starts
after the last reset. The first factor is the root or a reset, and the remaining factors
are measured in their original units. No estimate on their sum is assumed. -/
structure ProductAt (O : ∀ i, D.Operation E i) (ρ : EvaluationRadii) (v : ℝ)
    (r : Fin (R + 1)) (U : Config N C.size) (c : Form1 N C.size)
    (a b β : ℝ) (x : Site C.size) (σ : ℝ) where
  mem : x ∈ (D.level r).Y
  unit_nonneg : 0 ≤ a
  unit_le : a ≤ D.units r x
  spacing_nonneg : 0 ≤ b
  growth : ∀ i j, i < j → j ≤ C.k → ρ.ρ₀ j ≤ 3 / 4 * 2 ^ (j - i) * ρ.ρ₀ i
  radius : ρ.ρ₀ ((D.level r).m D.large x) ≤ ρ.ρ₀ (T.n r)
  Ktp : ℝ
  Cκ : ℝ
  Cprod : ℝ
  reset_nonneg : 0 ≤ Ktp
  link_nonneg : 0 ≤ Cκ
  prod_nonneg : 0 ≤ Cprod
  two : HasTwoFactorBoundAt C.toScales U a b β x Cprod
  n : ℕ
  index : Fin n → Fin (R + 1)
  distinct : Function.Injective index
  earlier : ∀ i, index i < r
  outside : ∀ i, x ∉ (D.level (index i)).inside
  excess : ∀ i, (O (index i)).excess x ≤ (O (index i)).nearSource x
  κ : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ κ i
  initial : κ 0 ≤ (C.L : ℝ) ^ 2 * T.τ₀ r ∨ ∃ s < r.val, T.second s ∧
    κ 0 ≤ (C.L : ℝ) ^ 2 * (Ktp * (T.e s * T.w s r))
  links : ∀ i : Fin n, κ (i.val + 1) ≤
    Cκ * (a / C.spacing ((D.level (index i)).o x) * (O (index i)).excess x)
  F : ℕ → Form1 N C.size
  Y : ℕ → Form1 N C.size
  start : IsLinkFactorAt C.toScales U (F 0) a b β x (κ 0)
  factors : ∀ i < n, IsLinkFactorAt C.toScales U (Y i) a b β x (κ (i + 1))
  product : ∀ i < n, F (i + 1) = movedForm (C.spacing 0) (Y i) (F i)
  agreement : ∀ p, C.spacing 0 * d1 x p ≤ b → ∀ μ,
    F n μ p = c μ p ∧ ∀ j, F n μ (p + unit _ j) = c μ (p + unit _ j)
  field_le : T.fieldBound C.L Ktp Cκ v ρ.ρ₀ r ≤ σ
  small : σ ≤ 1 / 128
  log : Cprod * σ ≤ 2 * Real.log 2

omit [CompactSpace G.carrier] [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- **Condition (b) at a site**, using the conclusions of `prop:membership-moves` from
the prefix. The first condition alone uses a spacing below the lattice spacing. -/
theorem ProductAt.condition_b {O : ∀ i, D.Operation E i} {v K a b β σ : ℝ}
    {V : Config N C.size} {c : Form1 N C.size} {x : Site C.size}
    (h : ProductAt O ρ v r V c a b β x σ) (hv : 0 ≤ v)
    (hn : StrictAnti fun s : Fin (R + 1) ↦ T.n s)
    (hm : ∀ s < r, (O s).Moves P ρ v K) :
    IsTwoUnitBoundAt C.toScales V c a b β x σ := by
  have hs := D.sum_le_fieldBound (E := fun i ↦ (O i).sourceBound) (P := P) (ρ := ρ)
    (K := K) (p := fun i ↦ (O i).pair) (V := fun i ↦ (O i).third)
    (source := fun i ↦ (O i).source) (nearSource := fun i ↦ (O i).nearSource)
    (excess := fun i ↦ (O i).excess) (κ := h.κ) hn h.mem h.unit_nonneg h.unit_le hv
    h.reset_nonneg h.link_nonneg h.growth h.radius h.index h.distinct h.earlier h.outside
    (fun i ↦ hm _ (h.earlier i)) h.excess h.initial h.links
  exact (through_field (ρ := ρ) h.prod_nonneg h.spacing_nonneg h.two h.nonneg h.start
    h.factors h.product h.agreement hs (h.field_le.trans h.small)
    ((mul_le_mul_of_nonneg_left h.field_le h.prod_nonneg).trans h.log)).mono
      h.spacing_nonneg h.field_le

/-- The remaining inputs to the second passage. The radius `δ` and constant `B` are
those for the bounded third pair, `d` and `Kt` those for the next base. The gain is
specified on every later domain. The two frame estimates are condition (b) with the
exclusion of `(9M_c - 2)a_h`. -/
structure Third (D : T.Geometry 𝔟 R) (H : Constants 𝔟 ν) (Q : ThroughNumbers)
    (s r : Fin (R + 1)) (gs : (D.level s).Grids) (A Aℝ : Set E)
    (U U₃ U' : GField G C.size) (F' : E → Form1 N C.size) (V : Config N C.size)
    (d Kt B δ b : ℝ) (O : ∀ i, D.Operation E i) (ρ : EvaluationRadii) (v : ℝ) where
  op : ROperationParams
  operation : op.toOperationParams = T.P s
  W : Finset (Site C.size)
  β' : ℝ
  t : ℝ
  e : ℝ
  α₀ : ℝ
  q : ℝ
  ε : ℝ
  σ : ℝ
  Z : MinimiserCentre G C.toScales
  h₀ : Site C.size → G.carrier
  Z₃ : ThirdPairData N C.toScales
  c : E → Config N C.size
  k : E → Site C.size → GLN
  w : E → Site C.size → GLN
  A₁ : E → Form1 N C.size
  family : (D.level s).term.IsThirdPairFamily op (D.level s).components gs.first 𝔟 W
    ((1 + ν.βd) / 2) β' t e (T.eb s) α₀ q ν.a₀v ε V Z h₀ Z₃ A Aℝ c k w A₁
  subset : (D.level r).Y ⊆ W
  neighbours : siteNbhd (D.level r).outer 2 ⊆ (D.level s).Y₁
  support : ∃ hM₁, ((D.level s).term.labelSetting 𝔟 D.large (D.level s).Y₁ W).IsSupport
    H.J.eM₁ hM₁ H.J.R₂
  centre : ((D.level s).term.labelSeqOn 𝔟 (D.level s).Y₁).IsRegularCentre 𝔟.hr 𝔟.hG
    ((D.level s).Y₁ ∩ W) ν.a₀v ν.a₁v Z
  nonneg : 0 ≤ Z.bound
  centre_le : Z.bound * Z.radius ≤ d
  base : Z₃.base = U.toConfig
  gauge : U₃.toConfig = Z₃.gaugeField
  z : Site C.size → G.carrier
  u : Site C.size → G.carrier
  centres : ∀ y, (z y : GLN) = Z₃.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ op.oldOrder (T.n s))
    (fun x ↦ (h₀ x : GLN)) y
  axial : u = ((D.level r).smallOld.chainNewSeq D.large).axialGaugeAt
    (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr z U₃
  next : U' = U₃.gauge u
  form : F' = fun p ↦ AdF1 (fun x ↦ (u x : GLN)) (Z₃.withThird (c p) (k p) (w p)).form
  gain : ∀ j : Fin (R + 1), s < j → T.w s j = (D.level s).term.unitGainOn op
    (D.level s).components gs.first (D.level j).Y (D.units j)
  first : ∀ p ∈ A, ∀ x ∈ (D.level r).Y, x ∉ siteNbhd (D.level s).inside
      ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ op.oldOrder (T.n s)) →
    Nonempty (ProductAt O ρ v r Z₃.base (A₁ p) (D.units r x) (C.spacing 0 / 2)
      ((1 + ν.βd) / 2) x σ)
  holder : ∀ p ∈ A, ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 → ∀ x ∈ 𝔖.Y,
    x ∉ siteNbhd (D.level s).inside ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ op.oldOrder (T.n s)) →
      Nonempty (ProductAt O ρ v r Z₃.base (A₁ p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
        ((1 + ν.βd) / 2) x σ)
  e_le : e ≤ d
  eb_le : T.eb s ≤ d
  half_le : α₀ ≤ d
  q_le : q ≤ d
  q_nonneg : 0 ≤ q
  data_nonneg : 0 ≤ ε
  field_nonneg : 0 ≤ σ
  small : H.J.IsThirdBaseSmall H.Kd ν H.cR H.CR C.M d Kt
    (T.regularity Q C.L r + Kt * (T.eb s + e) * T.w s r) σ ε
  bounded : e ≤ δ
  field_le : e ≤ 1 / (10240 * Real.sqrt N)
  plaq_le : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * Real.sqrt N)
  background_le : (C.L : ℝ) ^ 16 * T.eb s ≤ 1 / (48 * Real.sqrt N)
  coefficient : max (B * e) ((38 + 4608 * N) * e) ≤ Q.C₃₂ * T.e s
  scale : ℝ
  one_le_scale : 1 ≤ scale
  sum_nonneg : 0 ≤ b
  sum_le : σ ≤ scale * b
  reference_coeff : H.CR * (1 + 2 * Kt) ≤ Q.Kth
  form_coeff : Kt * (1 + H.J.B₃ + ν.bound) * scale ≤ Q.Kth

/-- The inputs for a second-kind step in Core `prop:membership-through`.
The configuration is specified on the entire domain. Its first bound uses the
enlargement of the third domain and its third bound uses the three settings.
Use the continuation of `eq:third-pair-base` on missing translated bonds. -/
structure ThirdStep (D : T.Geometry 𝔟 R) (H : Constants 𝔟 ν) (Q : ThroughNumbers)
    (s r : Fin (R + 1)) (gs : (D.level s).Grids) (A Aℝ : Set E)
    (U U₃ U' : GField G C.size) (F' : E → Form1 N C.size) (V : Config N C.size)
    (d Kt B δ b : ℝ) (O : ∀ i, D.Operation E i) (ρ : EvaluationRadii) (v : ℝ) where
  op : ROperationParams
  operation : op.toOperationParams = T.P s
  W : Finset (Site C.size)
  β' : ℝ
  t : ℝ
  e : ℝ
  α₀ : ℝ
  q : ℝ
  ε : ℝ
  σ : ℝ
  Z : MinimiserCentre G C.toScales
  h₀ : Site C.size → G.carrier
  Z₃ : ThirdPairData N C.toScales
  c : E → Config N C.size
  k : E → Site C.size → GLN
  w : E → Site C.size → GLN
  A₁ : E → Form1 N C.size
  family : (D.level s).term.IsThirdPairFamily op (D.level s).components gs.first 𝔟 W
    ((1 + ν.βd) / 2) β' t e (T.eb s) α₀ q ν.a₀v ε V Z h₀ Z₃ A Aℝ c k w A₁
  subset : (D.level r).Y ⊆ W
  support : ∃ hM₁, ((D.level s).term.labelSetting 𝔟 D.large (D.level s).Y₁ W).IsSupport
    H.J.eM₁ hM₁ H.J.R₂
  centre : ((D.level s).term.labelSeqOn 𝔟 (D.level s).Y₁).IsRegularCentre 𝔟.hr 𝔟.hG
    ((D.level s).Y₁ ∩ W) ν.a₀v ν.a₁v Z
  nonneg : 0 ≤ Z.bound
  centre_le : Z.bound * Z.radius ≤ d
  base : Z₃.base = U.toConfig
  gauge : U₃.toConfig = Z₃.gaugeField
  z : Site C.size → G.carrier
  u : Site C.size → G.carrier
  centres : ∀ y, (z y : GLN) = Z₃.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ op.oldOrder (T.n s))
    (fun x ↦ (h₀ x : GLN)) y
  axial : u = ((D.level r).smallOld.chainNewSeq D.large).axialGaugeAt
    (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr z U₃
  next : U' = U₃.gauge u
  form : F' = fun p ↦ AdF1 (fun x ↦ (u x : GLN))
    ((Z₃.withThird (c p) (k p) (w p)).baseForm (D.level s).Y₁ (D.level r).outer (A₁ p))
  gain : ∀ j : Fin (R + 1), s < j → T.w s j = (D.level s).term.unitGainOn op
    (D.level s).components gs.first (D.level j).Y (D.units j)
  first : ∀ p ∈ A, ∀ x ∈ (D.level r).outer, x ∉ siteNbhd (D.level s).inside
      ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ op.oldOrder (T.n s)) →
    Nonempty (ProductAt O ρ v r Z₃.base (A₁ p) (D.units r x) (C.spacing 0 / 2)
      ((1 + ν.βd) / 2) x σ)
  holder : ∀ p ∈ A, ∀ 𝔖, (D.level r).IsSetting D.large 𝔖 → ∀ x ∈ 𝔖.Y,
    x ∉ siteNbhd (D.level s).inside ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ op.oldOrder (T.n s)) →
      Nonempty (ProductAt O ρ v r Z₃.base (A₁ p) (𝔖.D.spacingAt x) (𝔖.D'.spacingAt x)
        ((1 + ν.βd) / 2) x σ)
  e_le : e ≤ d
  eb_le : T.eb s ≤ d
  half_le : α₀ ≤ d
  q_le : q ≤ d
  q_nonneg : 0 ≤ q
  data_nonneg : 0 ≤ ε
  field_nonneg : 0 ≤ σ
  small : H.J.IsThirdBaseSmall H.Kd ν H.cR H.CR C.M d Kt
    (T.regularity Q C.L r + Kt * (T.eb s + e) * T.w s r) σ ε
  bounded : e ≤ δ
  field_le : e ≤ 1 / (10240 * Real.sqrt N)
  plaq_le : (C.L : ℝ) ^ 2 * α₀ ≤ 1 / (1024 * Real.sqrt N)
  background_le : (C.L : ℝ) ^ 16 * T.eb s ≤ 1 / (48 * Real.sqrt N)
  coefficient : max (B * e) ((38 + 4608 * N) * e) ≤ Q.C₃₂ * T.e s
  scale : ℝ
  one_le_scale : 1 ≤ scale
  sum_nonneg : 0 ≤ b
  sum_le : σ ≤ scale * b
  reference_coeff : H.CR * (1 + 2 * Kt) ≤ Q.Kth
  form_coeff : Kt * (1 + H.J.B₃ + ν.bound) * scale ≤ Q.Kth

/-- The earlier collar hypothesis makes the continuation unnecessary. -/
def Third.toThirdStep {H : Constants 𝔟 ν} {gs : (D.level s).Grids}
    {U₃ U' : GField G C.size} {V : Config N C.size} {d Kt B δ b : ℝ}
    {O : ∀ i, D.Operation E i} {v : ℝ}
    (Z : D.Third H Q s r gs A Aℝ U U₃ U' F V d Kt B δ b O ρ v) :
    D.ThirdStep H Q s r gs A Aℝ U U₃ U' F V d Kt B δ b O ρ v :=
  { Z with
    first := fun p hp x hx ↦ Z.first p hp x ((D.level r).collars.third hx)
    form := by simpa only [ThirdPairData.baseForm_eq_form _ _ Z.neighbours] using Z.form }

/-- Absorb the two constants of the lower base into `eq:through-constants`. Here `b`
is the sum of the maximum and the radius term in `τ_r`. The coefficient bound for
the field from `lem:third-gauge-regular` also controls the unmultiplied error. -/
theorem ThirdStep.constants {H : Constants 𝔟 ν} {gs : (D.level s).Grids}
    {U₃ U' : GField G C.size} {V : Config N C.size} {d Kt B δ b : ℝ}
    {O : ∀ i, D.Operation E i} {v : ℝ}
    (Z : D.ThirdStep H Q s r gs A Aℝ U U₃ U' F V d Kt B δ b O ρ v)
    (hs : s < r) (hs' : T.second s) (ht : 1 ≤ Kt) (hα : 0 ≤ T.regularity Q C.L r)
    (hα' : 0 ≤ T.α' s r) (hb : 0 ≤ T.eb s) (hw : 0 ≤ T.w s r) (he : 0 ≤ Z.e) :
    H.CR * (T.regularity Q C.L r + Kt * (T.eb s + Z.e) * T.w s r) ≤ T.base Q C.L r ∧
    Kt * (1 + H.J.B₃ + ν.bound) *
      (H.CR * (T.regularity Q C.L r + Kt * (T.eb s + Z.e) * T.w s r) + Z.σ) ≤
        Q.Kth * (T.base Q C.L r + b) := by
  have ht₀ := zero_le_one.trans ht
  have he' : Z.e ≤ Q.C₃₂ * T.e s :=
    (le_mul_of_one_le_left he (by linarith [Nat.cast_nonneg (α := ℝ) N] :
      1 ≤ 38 + 4608 * (N : ℝ))).trans ((le_max_right _ _).trans Z.coefficient)
  have hew : Z.e * T.w s r ≤ T.regularity Q C.L r :=
    le_max_of_le_right (le_max_of_le_right ((mul_le_mul_of_nonneg_right he' hw).trans
      (le_maxBelow (u := fun j ↦ Q.C₃₂ * T.e j * T.w j r) hs hs')))
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hc : 1 ≤ 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ hL)) (le_add_of_nonneg_right Q.C₈.coe_nonneg)
  have hbw : T.eb s * T.w s r ≤ T.regularity Q C.L r := by
    refine le_max_of_le_right (le_max_of_le_left ?_)
    exact ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb hc) hw).trans
      (le_add_of_nonneg_left hα')).trans (le_maxBelow (u := fun j ↦ T.α' j r +
        11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈) * T.eb j * T.w j r) hs hs')
  have h₁ : H.CR * (T.regularity Q C.L r + Kt * (T.eb s + Z.e) * T.w s r) ≤
      T.base Q C.L r := by
    rw [ThroughFormation.base, ite_eq_right (show r.val ≠ 0 by omega)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Z.reference_coeff hα)
    rw [mul_assoc H.CR, add_mul, one_mul, mul_assoc Kt, add_mul, two_mul, add_mul, ← mul_add Kt]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hbw hew) ht₀)) (zero_le_one.trans H.one_le)
  have ht' : 0 ≤ T.base Q C.L r :=
    le_trans (mul_nonneg (zero_le_one.trans H.one_le) (by positivity)) h₁
  have hν : 0 ≤ ν.bound := by rw [H.bound]; exact H.Kd.B₆_nonneg
  have hJ := H.J.B₃_pos
  refine ⟨h₁, le_trans ?_ (mul_le_mul_of_nonneg_right Z.form_coeff (add_nonneg ht' Z.sum_nonneg))⟩
  rw [mul_assoc _ Z.scale, mul_add Z.scale]
  exact mul_le_mul_of_nonneg_left (add_le_add (h₁.trans
    (le_mul_of_one_le_left ht' Z.one_le_scale)) Z.sum_le) (by positivity)

/-- Absorb the two constants of the lower base into `eq:through-constants`. Here `b`
is the sum of the maximum and the radius term in `τ_r`. The coefficient bound for
the field from `lem:third-gauge-regular` also controls the unmultiplied error. -/
theorem Third.constants {H : Constants 𝔟 ν} {gs : (D.level s).Grids}
    {U₃ U' : GField G C.size} {V : Config N C.size} {d Kt B δ b : ℝ}
    {O : ∀ i, D.Operation E i} {v : ℝ}
    (Z : D.Third H Q s r gs A Aℝ U U₃ U' F V d Kt B δ b O ρ v)
    (hs : s < r) (hs' : T.second s) (ht : 1 ≤ Kt) (hα : 0 ≤ T.regularity Q C.L r)
    (hα' : 0 ≤ T.α' s r) (hb : 0 ≤ T.eb s) (hw : 0 ≤ T.w s r) (he : 0 ≤ Z.e) :
    H.CR * (T.regularity Q C.L r + Kt * (T.eb s + Z.e) * T.w s r) ≤ T.base Q C.L r ∧
    Kt * (1 + H.J.B₃ + ν.bound) *
      (H.CR * (T.regularity Q C.L r + Kt * (T.eb s + Z.e) * T.w s r) + Z.σ) ≤
        Q.Kth * (T.base Q C.L r + b) := by
  exact Z.toThirdStep.constants hs hs' ht hα hα' hb hw he

/-- The estimates needed in addition to the base, in every unit still to come. -/
def Later (D : T.Geometry 𝔟 R) (Q : ThroughNumbers) (P : PairSpaceParams N C G)
    (ρ : EvaluationRadii) (s : Fin (R + 1)) (U : GField G C.size) : Prop :=
  ∀ j, s ≤ j → IsUnitRegularOn C.toScales 𝔟.hG (D.level j).Y (D.units j)
    (T.regularity Q C.L j) U.toConfig ∧ D.LayerGaugesAt P ρ j U

/-- **Passage at a level of the second kind.** The same four constants serve for
every adjacent pair. Apply `prop:third-pair-base` at the next level, but
`lem:third-gauge-regular` separately in the units of *each* later level. -/
theorem exists_second_baseForm (G : GaugeGroup N) [CompactSpace G.carrier]
    {rG : ℝ} (hr : G.IsLogRadius rG) (L : ℕ) :
    ∃ d Kt B δ : ℝ, 0 < d ∧ 1 ≤ Kt ∧ 0 < B ∧ 0 < δ ∧
    ∀ {C : CubeSystem} {𝔟 : BoundaryParams C G} {T : ThroughFormation} {R : ℕ}
      {D : T.Geometry 𝔟 R} {s r : Fin (R + 1)} {g : ∀ i, (D.level i).Grids}
      {ν : FlowNumbers} {Q : ThroughNumbers} {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
      {A Aℝ : Set E} {U U₀ U' : GField G C.size} {F F' : E → Form1 N C.size}
      {V : Fin (R + 1) → Config N C.size} {O : ∀ i, D.Operation E i}
      {v K b : ℝ} (H : Constants 𝔟 ν),
      𝔟.r = rG → C.L = L → ν.a₀v ≤ d → ν.bound * ν.radius ≤ d → A.Nonempty →
      (10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈)) →
      s < r → T.second s → StrictAnti (fun i : Fin (R + 1) ↦ T.n i) →
      0 ≤ T.regularity Q C.L r → 0 ≤ T.α' s r → 0 ≤ T.eb s → 0 ≤ T.w s r →
      D.Domains r (g r) → D.ThroughLayers (g 0) ν A Aℝ U₀ F H.multiplier P ρ V →
      D.Later Q P ρ s U → 0 ≤ v → (∀ i < r, (O i).Moves P ρ v K) →
      ∀ Z : D.ThirdStep H Q s r (g s) A Aℝ U (O s).third U' F' (V s) d Kt B δ b O ρ v,
      (D.BaseAt r (g r) ν A Aℝ U' F' H.multiplier (T.base Q C.L r)
        (Q.Kth * (T.base Q C.L r + b)) ∧
        ∀ p ∈ A, EqOnBondsIn (D.level r).Y (expMul (C.spacing 0 : ℂ) (F' p) U'.toConfig)
          ((Z.Z₃.withThird (Z.c p) (Z.k p) (Z.w p)).config.gauge fun x ↦ (Z.u x : GLN))) ∧
      D.Later Q P ρ r U' := by
  obtain ⟨d, Kt, hd, ht, chain⟩ := Label.IsThirdPairFamily.exists_isChainBase_baseForm G hr L
  obtain ⟨B, hB, δ, hδ, bounded⟩ := Label.IsThirdPairInput.exists_isThirdPairBounded N
  refine ⟨d, Kt, B, δ, hd, ht, hB, hδ, ?_⟩
  intro C 𝔟 T R D s r g ν Q P ρ A Aℝ U U₀ U' F F' V O v K b H
    hrG hL hd₀ hd₁ hA h₈ hs hkind hn hα hα' hb hw hy hroot hprev hv hm Z
  have heq : (D.level s).term.chainNbhd Z.op.toOperationParams (D.level s).components 2 =
      (D.level s).inside :=
    congrArg (fun p ↦ (D.level s).term.chainNbhd p (D.level s).components 2) Z.operation
  have hbase (j) (hj : s < j) : IsUnitRegularOn C.toScales 𝔟.hG (D.level j).Y (D.units j)
      (T.regularity Q C.L j) Z.Z₃.base := by
    rw [Z.base]
    exact (hprev j hj.le).1
  obtain ⟨a, ha⟩ := hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho, -⟩ := Z.family.exists_isThirdPairOperation a ha
  obtain ⟨href, hform⟩ := Z.constants hs hkind ht hα hα' hb hw ho.bound_nonneg
  constructor
  · obtain ⟨-, hV⟩ := hroot.condition_a hs hkind (hbase r hs) hb hw
    have pair := chain (F := (O s).third) (s := Z.z) (u := Z.u)
      (α := T.regularity Q C.L r) (σ := Z.σ) (ν := ν)
      (Y₁ := (g r).first) (Y₂ := (g r).second) (Y₃ := (g r).third) (Y' := (D.level r).Y)
      Z.family ⟨a, ha⟩ (D.level r).smallOld D.large hL hrG H.minimiser H.orbit H.support
      H.reference H.one_le H.boxes H.exponent H.radius₀ H.radius₁ H.bound hd₀ hd₁
      (hn hs).le hy.large hy.positive hy.lower hy.first hy.second hy.third (collars (g := g r))
    have hsub := D.Y_subset_Y₁ hs
    rw [← (g s).first_eq] at hsub
    have hpair := pair (subset_inter hsub Z.subset)
      (fun _ hx ↦ D.m_le_o hs hx) (by rw [(g s).first_eq]; exact Z.support)
      (by rw [(g s).first_eq]; exact Z.centre) Z.nonneg Z.centre_le Z.gauge Z.centres Z.axial
      ((hbase r hs).mono sdiff_subset le_rfl) (by rw [heq]; exact hV.inter)
      (by
        rw [heq, (g r).third_eq]
        intro p hp x hx hx'
        obtain ⟨h⟩ := Z.first p hp x hx hx'
        exact (h.condition_b hv hn hm).unitNorm_le)
      (by
        rw [heq, (g r).third_eq, (g r).second_eq, (g r).first_eq]
        intro p hp 𝔖 hS x hx hx'
        obtain ⟨h⟩ := Z.holder p hp 𝔖 hS x hx hx'
        exact h.condition_b hv hn hm)
      hα Z.field_nonneg Z.data_nonneg Z.q_nonneg Z.e_le Z.eb_le Z.half_le Z.q_le
      (by erw [← Z.gain r hs]; exact Z.small)
    erw [← Z.gain r hs] at hpair
    have hbform : (C.pi (T.n r) (D.level r).term.ord_le).enlargeSites 1
        ((C.pi (T.n r) (D.level r).term.ord_le).unionSites (g r).third) = (D.level r).outer := by
      rw [(g r).third_eq]; rfl
    rw [hbform, (g s).first_eq] at hpair
    constructor
    · rw [Z.next]
      conv => arg 8; rw [Z.form]
      exact base_mono (D := D) (r := r) (g := g r) (KΛ := H.multiplier) hpair.1
        (by unfold Constants.multiplier; positivity) href hform
    · intro p hp
      conv => arg 2; rw [Z.next]; arg 2; rw [Z.form]
      exact (hpair.2 p hp).mono (D.Y_subset_Y₁ hs)
  have hz := bounded ho.isThirdPairInput ho.isGField_base 𝔟.hG (by have := D.large; omega)
    ho.fourteen_le ho.eMc_add_two_le ho.areSmallOld ho.isUnionOfComponents ho.isThirdPairData
    ho.isThirdPairNear ho.isSecondBoxes ho.exponent_nonneg ho.exponent_le ho.exponent_le_one
    ho.base_nonneg ho.spacing_div_mul_le Z.bounded
  intro j hj
  have hj' := hs.trans_le hj
  rw [Z.next]
  refine ⟨?_, (hm s hs).layerGauges hj' (hn hj') Z.u⟩
  rw [GField.toConfig_gauge, Z.gauge]
  exact D.third_regular hj' hkind Z.operation (g s).first_eq.ge ho hz Z.field_le Z.plaq_le
    Z.background_le h₈ Z.coefficient (Z.gain j hj') (hbase j hj')
    (hroot.background s j hj' hkind) Z.u

/-- **Passage at a level of the second kind.** The same four constants serve for
every adjacent pair. Apply `prop:third-pair-base` at the next level, but
`lem:third-gauge-regular` separately in the units of *each* later level. -/
theorem exists_second (G : GaugeGroup N) [CompactSpace G.carrier]
    {rG : ℝ} (hr : G.IsLogRadius rG) (L : ℕ) :
    ∃ d Kt B δ : ℝ, 0 < d ∧ 1 ≤ Kt ∧ 0 < B ∧ 0 < δ ∧
    ∀ {C : CubeSystem} {𝔟 : BoundaryParams C G} {T : ThroughFormation} {R : ℕ}
      {D : T.Geometry 𝔟 R} {s r : Fin (R + 1)} {g : ∀ i, (D.level i).Grids}
      {ν : FlowNumbers} {Q : ThroughNumbers} {P : PairSpaceParams N C G} {ρ : EvaluationRadii}
      {A Aℝ : Set E} {U U₀ U' : GField G C.size} {F F' : E → Form1 N C.size}
      {V : Fin (R + 1) → Config N C.size} {O : ∀ i, D.Operation E i}
      {v K b : ℝ} (H : Constants 𝔟 ν),
      𝔟.r = rG → C.L = L → ν.a₀v ≤ d → ν.bound * ν.radius ≤ d → A.Nonempty →
      (10 * (C.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (C.L : ℝ) ^ 36 * (1 + Q.C₈)) →
      s < r → T.second s → StrictAnti (fun i : Fin (R + 1) ↦ T.n i) →
      0 ≤ T.regularity Q C.L r → 0 ≤ T.α' s r → 0 ≤ T.eb s → 0 ≤ T.w s r →
      D.Domains r (g r) → D.ThroughLayers (g 0) ν A Aℝ U₀ F H.multiplier P ρ V →
      D.Later Q P ρ s U → 0 ≤ v → (∀ i < r, (O i).Moves P ρ v K) →
      ∀ Z : D.Third H Q s r (g s) A Aℝ U (O s).third U' F' (V s) d Kt B δ b O ρ v,
      (D.BaseAt r (g r) ν A Aℝ U' F' H.multiplier (T.base Q C.L r)
        (Q.Kth * (T.base Q C.L r + b)) ∧
        ∀ p ∈ A, EqOnBondsIn (D.level r).Y (expMul (C.spacing 0 : ℂ) (F' p) U'.toConfig)
          ((Z.Z₃.withThird (Z.c p) (Z.k p) (Z.w p)).config.gauge fun x ↦ (Z.u x : GLN))) ∧
      D.Later Q P ρ r U' := by
  obtain ⟨d, Kt, B, δ, hd, ht, hB, hδ, pass⟩ := exists_second_baseForm (E := E) G hr L
  refine ⟨d, Kt, B, δ, hd, ht, hB, hδ, ?_⟩
  intro C 𝔟 T R D s r g ν Q P ρ A Aℝ U U₀ U' F F' V O v K b H
    hrG hL hd₀ hd₁ hA h₈ hs hkind hn hα hα' hb hw hy hroot hprev hv hm Z
  exact pass (g := g) H hrG hL hd₀ hd₁ hA h₈ hs hkind hn hα hα' hb hw hy hroot hprev hv hm
    Z.toThirdStep

/-- The induction hypothesis at a level of `prop:membership-through`, including the
constants for the prefix ending here. -/
structure AtLevel (D : T.Geometry 𝔟 R) (s : Fin (R + 1)) (g : (D.level s).Grids)
    (H : Constants 𝔟 ν) (A Aℝ : Set E) (O : D.Operation E s)
    (P : PairSpaceParams N C G) (ρ : EvaluationRadii) (a : AdmissibleConstants)
    (S : ParameterSystem) (ĝ : ℕ → ℝ) (K : ChainConditionNumbers) (Q : ThroughNumbers)
    (f C₁ a₁ K₀ : ℝ) : Prop where
  conditions : T.Conditions K Q a S ĝ f C₁ a₁ s
  chain : D.BaseAt s g ν A Aℝ O.U O.F H.multiplier (T.base Q C.L s)
    (T.form Q C.L K.ν₁ (T.radius S f) s)
  later : D.Later Q P ρ s O.U
  bound : T.base Q S.L s + T.form Q S.L K.ν₁ (T.radius S f) s ≤
    throughConstant a Q.Kth f C₁ * Real.log (ĝ (T.n s) ^ (-2 : ℤ)) ^ throughExponent a a₁ *
      S.ε (T.n s)
  relative : T.base Q S.L s + T.form Q S.L K.ν₁ (T.radius S f) s ≤
    2 * Q.Kth ^ 2 * (K₀ + 2) * T.radius S f s

/-- **Induction on the levels of a formation** (Core `prop:membership-through`).
The numerical estimates for the next prefix are asked only after the current base and
the explicit conditions have been obtained. The inputs still required from the analysis
of the operation are the frame estimates in `Frame`, the family and estimates in `ThirdStep`,
and the application of `prop:membership-moves` at a level. The bound relative to the
radius at the root uses `K_th ≥ 3/2`. -/
theorem exists_membership_through_baseForm (G : GaugeGroup N) [CompactSpace G.carrier]
    {rG : ℝ} (hr : G.IsLogRadius rG) {L : ℕ} (hL : 1 < L) (M : ℕ)
    (ha : a.ChainExponents) (hK : K.ν₁ ≤ 1) (hQ : 3 / 2 ≤ Q.Kth)
    (hf : 0 < f) (hC₁ : 0 ≤ C₁) (ha₁ : a.p₀ + a₁ < a.q₀ + a.r) (hK₀ : 1 ≤ K₀) :
    ∃ d Kt B δ : ℝ, 0 < d ∧ 1 ≤ Kt ∧ 0 < B ∧ 0 < δ ∧
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
    ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {𝔟 : BoundaryParams S.toCubeSystem G} {T : ThroughFormation} {R : ℕ}
      (D : T.Geometry 𝔟 R) (g : ∀ i, (D.level i).Grids) (O : ∀ i, D.Operation E i)
      {ν : FlowNumbers} (H : Constants 𝔟 ν) {A Aℝ : Set E}
      (P : PairSpaceParams N S.toCubeSystem G) (ρ : EvaluationRadii) (Ksrc : ℝ),
      𝔟.r = rG → ν.a₀v ≤ d → ν.bound * ν.radius ≤ d → A.Nonempty →
      (10 * (S.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (S.L : ℝ) ^ 36 * (1 + Q.C₈)) →
      H.CR ≤ Q.Kth → T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ 0 →
      T.t₁ ≤ K₀ * T.radius S f 0 →
      (∀ r ≤ R, T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤ K₀ * T.radius S f r) →
      D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F H.multiplier P ρ (fun s ↦ (O s).background) →
      (∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ →
        (O s).Moves P ρ K.ν₁ Ksrc) →
      (∀ s r : Fin (R + 1), s.val + 1 = r.val →
        D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ →
        (O s).Moves P ρ K.ν₁ Ksrc →
        T.Conditions K Q a S ĝ f C₁ a₁ r ∧ D.Domains r (g r) ∧
        (¬ T.second s → (O r).U = (O s).U ∧ (O r).F = (O s).frame ∧
          T.regularity Q S.L r ≤ H.cR ∧
          T.regularity Q S.L r ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * S.M)) ∧
          D.Frame r ν A Aℝ (O s).U (O s).frame (T.form Q S.L K.ν₁ (T.radius S f) r)) ∧
        (T.second s → 0 ≤ T.eb s ∧ Nonempty (D.ThirdStep H Q s r (g s) A Aℝ (O s).U (O s).third
          (O r).U (O r).F (O s).background d Kt B δ
          (max (T.τ₀ r) (T.maxBelow r (fun j ↦ T.e j * T.w j r)) + K.ν₁ * T.radius S f r)
          O ρ K.ν₁))) →
      ∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ ∧
        (O s).Moves P ρ K.ν₁ Ksrc := by
  obtain ⟨d, Kt, B, δ, hd, ht, hB, hδ, pass⟩ := exists_second_baseForm (E := E) G hr L
  refine ⟨d, Kt, B, δ, hd, ht, hB, hδ, ?_⟩
  filter_upwards [a.eventually_throughConditions ha K hK Q hL M hf hC₁ ha₁]
    with γ bounds S ĝ hS hγ hSL hSM 𝔟 T R D g O ν H A Aℝ P ρ Ksrc hrG hd₀ hd₁ hA h₈ hCR hT
      h₀ ht₁ hdata root moves step s
  have hk : 0 ≤ H.multiplier := by unfold Constants.multiplier; positivity
  have hnum (s : Fin (R + 1)) (hc : T.Conditions K Q a S ĝ f C₁ a₁ s) :=
    bounds hS hγ hSL hSM T s (hT.mono (Nat.le_of_lt_succ s.isLt)) hc
  have finish (s : Fin (R + 1)) (hc : T.Conditions K Q a S ĝ f C₁ a₁ s)
      (hb : D.BaseAt s (g s) ν A Aℝ (O s).U (O s).F H.multiplier (T.base Q S.L s)
        (T.form Q S.L K.ν₁ (T.radius S f) s)) (hl : D.Later Q P ρ s (O s).U) :
      D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ := by
    obtain ⟨h, h'⟩ := hnum s hc
    subst hSL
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
    have hm := moves i.castSucc ih
    obtain ⟨hc, hy, first, second⟩ := step i.castSucc i.succ rfl ih hm
    have hr' := Nat.le_of_lt_succ i.succ.isLt
    have hα := hT.regularity_nonneg (Q := Q) (L := S.L) hr'
    by_cases hkind : T.second i.castSucc
    · obtain ⟨hb, ⟨Z⟩⟩ := second hkind
      obtain ⟨⟨hchain, -⟩, hl⟩ := pass (D := D) (g := g) H hrG hSL hd₀ hd₁ hA h₈ hs hkind
        (fun _ j hj ↦ hT.order_lt _ _ hj (Nat.le_of_lt_succ j.isLt)) hα
        (hT.α'_nonneg _ _ hs hr' hkind) hb (hT.w_nonneg _ _ hs hr' hkind) hy root ih.later
        K.ν₁_pos.le (fun j hj ↦ moves j (hprev j (Nat.le_of_lt_succ hj))) Z
      rw [← add_assoc] at hchain
      exact finish _ hc hchain hl
    obtain ⟨he, hF, hαc, hαM, hframe⟩ := first hkind
    apply finish _ hc
    · rw [he, hF]
      exact first_base (g := g) H hs hy ih.chain (ih.later _ hs.le).1 hα hαc hαM
        (by rw [base, ite_eq_right (by simp)]; exact mul_le_mul_of_nonneg_right hCR hα) hframe
    · rw [he]
      exact fun j hj ↦ ih.later j (hs.le.trans hj)

/-- **Induction on the levels of a formation** (Core `prop:membership-through`).
The numerical estimates for the next prefix are asked only after the current base and
the explicit conditions have been obtained. The inputs still required from the analysis
of the operation are the frame estimates in `Frame`, the family and estimates in `Third`,
and the application of `prop:membership-moves` at a level. The bound relative to the
radius at the root uses `K_th ≥ 3/2`. -/
theorem exists_membership_through (G : GaugeGroup N) [CompactSpace G.carrier]
    {rG : ℝ} (hr : G.IsLogRadius rG) {L : ℕ} (hL : 1 < L) (M : ℕ)
    (ha : a.ChainExponents) (hK : K.ν₁ ≤ 1) (hQ : 3 / 2 ≤ Q.Kth)
    (hf : 0 < f) (hC₁ : 0 ≤ C₁) (ha₁ : a.p₀ + a₁ < a.q₀ + a.r) (hK₀ : 1 ≤ K₀) :
    ∃ d Kt B δ : ℝ, 0 < d ∧ 1 ≤ Kt ∧ 0 < B ∧ 0 < δ ∧
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
    ĝ S.k ≤ γ → S.L = L → S.M = M →
    ∀ {𝔟 : BoundaryParams S.toCubeSystem G} {T : ThroughFormation} {R : ℕ}
      (D : T.Geometry 𝔟 R) (g : ∀ i, (D.level i).Grids) (O : ∀ i, D.Operation E i)
      {ν : FlowNumbers} (H : Constants 𝔟 ν) {A Aℝ : Set E}
      (P : PairSpaceParams N S.toCubeSystem G) (ρ : EvaluationRadii) (Ksrc : ℝ),
      𝔟.r = rG → ν.a₀v ≤ d → ν.bound * ν.radius ≤ d → A.Nonempty →
      (10 * (S.L : ℝ) ^ 16 * (1 + 512 * N) ≤ 11 * (S.L : ℝ) ^ 36 * (1 + Q.C₈)) →
      H.CR ≤ Q.Kth → T.IsFormation a S ĝ R → T.Conditions K Q a S ĝ f C₁ a₁ 0 →
      T.t₁ ≤ K₀ * T.radius S f 0 →
      (∀ r ≤ R, T.α₀ r + T.τ₀ r + T.maxBelow r (fun s ↦ T.α' s r) ≤ K₀ * T.radius S f r) →
      D.ThroughLayers (g 0) ν A Aℝ (O 0).U (O 0).F H.multiplier P ρ (fun s ↦ (O s).background) →
      (∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ →
        (O s).Moves P ρ K.ν₁ Ksrc) →
      (∀ s r : Fin (R + 1), s.val + 1 = r.val →
        D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ →
        (O s).Moves P ρ K.ν₁ Ksrc →
        T.Conditions K Q a S ĝ f C₁ a₁ r ∧ D.Domains r (g r) ∧
        (¬ T.second s → (O r).U = (O s).U ∧ (O r).F = (O s).frame ∧
          T.regularity Q S.L r ≤ H.cR ∧
          T.regularity Q S.L r ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * S.M)) ∧
          D.Frame r ν A Aℝ (O s).U (O s).frame (T.form Q S.L K.ν₁ (T.radius S f) r)) ∧
        (T.second s → 0 ≤ T.eb s ∧ Nonempty (D.Third H Q s r (g s) A Aℝ (O s).U (O s).third
          (O r).U (O r).F (O s).background d Kt B δ
          (max (T.τ₀ r) (T.maxBelow r (fun j ↦ T.e j * T.w j r)) + K.ν₁ * T.radius S f r)
          O ρ K.ν₁))) →
      ∀ s, D.AtLevel s (g s) H A Aℝ (O s) P ρ a S ĝ K Q f C₁ a₁ K₀ ∧
        (O s).Moves P ρ K.ν₁ Ksrc := by
  obtain ⟨d, Kt, B, δ, hd, ht, hB, hδ, pass⟩ :=
    exists_membership_through_baseForm (E := E) G hr hL M ha hK hQ hf hC₁ ha₁ hK₀
  refine ⟨d, Kt, B, δ, hd, ht, hB, hδ, ?_⟩
  filter_upwards [pass] with γ Hγ S ĝ hS hγ hSL hSM 𝔟 T R D g O ν H A Aℝ P ρ Ksrc
    hrG hd₀ hd₁ hA h₈ hCR hT h₀ ht₁ hdata root moves step
  refine Hγ hS hγ hSL hSM D g O H P ρ Ksrc hrG hd₀ hd₁ hA h₈ hCR hT h₀ ht₁ hdata root moves ?_
  intro s r hsr ih hm
  obtain ⟨hc, hy, first, second⟩ := step s r hsr ih hm
  exact ⟨hc, hy, first, fun h ↦ ⟨(second h).1, (second h).2.map Third.toThirdStep⟩⟩

end CoreLean.WilsonLoop.ThroughFormation.Geometry
