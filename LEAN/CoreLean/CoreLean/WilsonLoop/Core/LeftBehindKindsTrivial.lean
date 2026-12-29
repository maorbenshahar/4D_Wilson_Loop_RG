module

public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.LeftBehindKinds
public import CoreLean.WilsonLoop.Core.LeftBehindPairsRotation

/-!
# The hypotheses on the third pairs hold together — Core `cor:left-behind-pairs`

The theorems on the terms left behind assume the conclusion of Core `prop:membership-operation`
(`Label.LeftBehindEntries.HasThirdPairs`), that the terms are read at the third pairs
(`Label.LeftBehindEntries.IsThirdReading`), and the bounds of the rotation (`IsThirdRotation`).
Here they are proved at the trivial pair with vanishing fields, where all three configurations of
the chain are `1`: over the domains of any chain of the constructions whose reading set misses the
treated components, and without further conditions on the domains for the chain on the whole torus
with no treated components (`ConstructionChain.torus`).  The classes are the concrete ones,
`ConstructionNumbers.classes`.

## Main definitions

* `TermArgument.trivial`, `Label.LeftBehindPoint.trivial`, `Label.LeftBehindEntries.trivial`: the
  trivial argument of a term, the trivial point, and the trivial entries.

## Main statements

* `Label.AreSmallOld.chainArgument_trivial`: the argument at the third configuration is trivial.
* `ConstructionChain.hasThirdPairs_trivial`, `.isThirdReading_trivial`: the third pairs over the
  domains of a chain of the constructions, and the reading of a term at them.
* `ConstructionChain.exists_isThirdReading_torus`: **the hypotheses hold together** for the empty
  family of components.
* `isThirdRotation_one`: the rotation `1`.

## References

* Core `cor:left-behind-pairs`, `prop:membership-operation`, `def:evaluation-pairs`,
  `def:chain-pair`, `def:chain-fields`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q K V : Type*}

/-- **The rotation `1` has the bounds of `lem:argument-gauge`(ii) and `lem:component-rotation`**. -/
theorem isThirdRotation_one [NeZero N] {m : ℕ} [NeZero m] {Ω : ℕ → Finset (Site m)}
    {ρ : BoundaryRadii} {j : ℕ} {W Z S : Finset (Site m)} (hρ : ρ.IsValid j) :
    IsThirdRotation G Ω ρ j n W Z S 1 where
  mem _ _ := one_mem _
  outside _ _ _ _ i h₁ hij _ _ := adBound_of_mem G.carrier.one_mem (by
    have := (hρ.rotation_mem i h₁ hij).1
    have : 0 ≤ 1 / 16 * (ρ.rotation i * 2⁻¹ ^ (n - i)) := by positivity
    linarith)
  inside x hx _ hxW i h₁ hij hxi hxi' := (isRotationOff_one (G := G) (Ω := Ω) (W := W) (S := S) hρ
    x hx).2 hxW i h₁ hij hxi hxi'

/-- The trivial argument of a term: the pair `(1, 0)`, the rotation `1`, and vanishing fields. -/
def TermArgument.trivial (N m : ℕ) (q : Q) : TermArgument N m Q := ⟨1, 0, 0, q, 1, 0⟩

theorem TermArgument.pairOn_trivial {m : ℕ} [NeZero m] (q : Q) (S : Finset (Site m)) :
    (TermArgument.trivial N m q).pairOn S = .trivial :=
  rfl

theorem TermArgument.gauge_one_trivial {m : ℕ} [NeZero m] (q : Q) :
    (TermArgument.trivial N m q).gauge 1 = .trivial N m q := by
  have h₁ : (1 : Config N m).gauge 1 = 1 := by simp
  have h₂ : AdF1 (1 : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) 0 = 0 := by simp
  have h₃ : adForms (1 : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) (0 : ScaleForms N m) = 0 := by
    funext i; exact h₂
  simp only [TermArgument.gauge, TermArgument.trivial, h₁, h₂, h₃, one_mul]

/-- Every term has one value at an argument and at its transform by `1`. -/
theorem TermAction.isFamilyInvariantAt_one (T : TermAction N C Q) (D : DensityCouplings N C)
    (ℓ : Label C n) (i : TermIndex C) (A : TermArgument N C.size Q) :
    T.IsFamilyInvariantAt D ℓ 1 i A := by
  have h {ι : Type} (F : ι → Form1 N C.size) :
      adForms (1 : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) F = F := by
    funext i μ x
    simp [adForms, AdF1]
  cases i <;> simp [IsFamilyInvariantAt, PairOn.gauge_one, h]

namespace Label

/-- The trivial point: the pair `(1, 0)`, the rotation `1`, trivial fields of the label in the
components and vanishing fields otherwise. -/
def LeftBehindPoint.trivial (ℓ : Label C n) (P : OperationParams) (hG : G.LieInput) (q : Q) :
    ℓ.LeftBehindPoint P hG Q where
  frame := .ofPair 1 0
  rotation := 1
  boundary := 0
  fields := 0
  pending := q
  old := fun _ ↦ 1
  box := 0
  coord := fun _ _ _ ↦ 0

theorem LeftBehindPoint.componentFields_trivial {P : OperationParams} {hG : G.LieInput} (q : Q) :
    (LeftBehindPoint.trivial ℓ P hG q).componentFields = fun _ ↦ .trivial C n P G := by
  funext X
  exact congrArg _ (funext₂ fun _ _ ↦ map_zero (lieForm hG _))

/-- The trivial entries: the trivial frames, the rotation `1` and vanishing boundary fields; the
numbers and the forms, which the terms (K1), (K2) do not read, are `0`. -/
def LeftBehindEntries.trivial (N : ℕ) (ℓ : Label C n) (K : Type*) : LeftBehindEntries N ℓ K where
  frames _ _ := .trivial N C.size
  rotation _ := 1
  boundary _ _ := 0
  number _ _ := 0
  outerForm _ _ _ _ := 0
  boxRemainder _ _ := 0

variable [NeZero N] [CompactSpace G.carrier]

/-- **The argument of a term at the third configuration is trivial at the trivial pair** (Core
`def:term-pieces`(iii)). -/
theorem AreSmallOld.chainArgument_trivial {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {s : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {κ : ℝ}
    {𝒟 : FieldDomains C}
    {E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟} {𝒴 : ℓ.ChainRegions} {t : ℓ.ChainParameters}
    (H : 𝒵.IsTrivial h𝒳 hL 𝔫 s) (ha : 0 ≤ 𝔫.cubeTest.a₀v) (hs : 0 ≤ s)
    (hd : 𝒵.chain.labelData = fun _ ↦ 1) (hf : 𝒵.chain.field₁ = 1)
    (ht : ℓ.IsChainParameters P.toOperationParams 𝒳 κ 𝒴.pair 𝒴.third 𝒴.second t.s₃ t.s₂ t.s₁)
    {L₀ : ℕ} {W : LocalisationWalkConstants L₀} {γ : ℝ} (hγ : 0 < γ) (hE : E.IsSupplied W γ)
    (q : Q) :
    h𝒳.chainArgument hL 𝔫 R s 𝒵 E (.trivial N ℓ K) (.trivial ℓ _ _ q) 𝒴 t =
      .trivial N C.size q := by
  have h : h𝒳.chainConfig hL 𝔫 R s 𝒵 E (.trivial N ℓ K) (.trivial ℓ _ _ q) 𝒴 t = 1 := by
    rw [chainConfig, LeftBehindPoint.componentFields_trivial]
    exact regionConfig_one H ha hs hd hf ht hγ hE
  rw [chainArgument, h, current_one]
  rfl

end Label

open Label LeftBehindEntries

variable [NeZero N]

/-- **The trivial pair is a pair of the kind (ii)** (Core `def:evaluation-pairs`(ii),
`prop:membership-operation`), if the class of the chains has it over the trivial pair of an
admissible set at the scale `n` and a label which contains `ℓ` up to the scale `j ≤ n`. -/
theorem Label.trivial_mem_operationChainPairs {Pp : PairSpaceParams N C G}
    {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii} {𝓚 : ConstructionClasses C G}
    {j : ℕ} {Y S : Finset (Site C.size)} {Ω' : ℕ → Finset (Site C.size)} (hj : j ≤ n)
    (hY : Y ∈ Ds n) (hS : S ∈ Ds j) (hΩ : ∀ l ≤ j, ℓ.Ω l ⊆ Ω' l)
    (hc : (PairOn.trivial, 1) ∈ 𝓚.chain Ω' n Y PairOn.trivial 1 0 S) :
    (PairOn.trivial : PairOn N S) ∈ ℓ.operationChainPairs Pp Ds Rr 𝓚 j S := by
  have hU : SupportField.restrict S ((1 : SupportField G S).extend 1) = 1 :=
    SupportField.restrict_extend _ _
  have h : IsConstructionPair Pp Ds Rr 𝓚 n .chain ℓ.Ω j S
      ((PairOn.trivial : PairOn N S).restrict Subset.rfl)
      (SupportField.restrict S ((1 : SupportField G S).extend 1)) 0 :=
    .chain (.trivial hY ℓ.ord_le)
      ⟨⟨0, 0, isLayerPairRep_trivial_scaledBounds Pp.β_lt_one.le Pp.Br_nonneg⟩, fun hκ ↦ by
        simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩ (WithTop.coe_lt_top n) hc Subset.rfl
      ⟨hj, hΩ, hS, by
        rw [hU]
        exact ⟨0, 0, isLayerPairRep_trivial_plusBounds Pp.β_pos.le Pp.β_lt_one.le Pp.Br_nonneg⟩⟩
  rw [hU] at h
  exact ⟨n, 1, 0, h, fun _ ↦
    ⟨⟨0, 0, isLayerPairRep_trivial_scaledBounds Pp.β_lt_one.le Pp.Br_nonneg⟩, fun hκ ↦ by
      simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩⟩

variable [CompactSpace G.carrier] {A : ConstructionNumbers C G}

namespace ConstructionChain

variable (d : ConstructionChain A ℓ)

section Domains

variable {𝒵 : ℓ.BodyCentre d.P.toOperationParams G d.stages.cubeTest.hG}
  {κ r : ℝ} {E : ChainFamilies d.small d.hL d.stages.toBoundaryParams κ}
  {L₀ : ℕ} {W : LocalisationWalkConstants L₀} {γ : ℝ}
  (H : 𝒵.IsTrivial d.small d.hL d.stages d.s) (ha : 0 ≤ d.stages.cubeTest.a₀v) (hs : 0 ≤ d.s)
  (hd : 𝒵.chain.labelData = fun _ ↦ 1) (hf : 𝒵.chain.field₁ = 1)
  (hγ : 0 < γ) (hE : E.IsSupplied W γ) (hr : r ≤ Real.exp κ) (q : Q)

include H ha hs hd hf hγ hE hr

/-- The argument of the Core is trivial at the trivial pair (Core `def:term-pieces`(iii)). -/
theorem thirdArgument_trivial {x : V × (Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ)} (hx : x.2 ∈ ball 0 r) :
    thirdArgument (fun _ : V ↦ .trivial N ℓ K) d.small d.rotation d.s 𝒵 E
      (fun _ ↦ .trivial ℓ _ _ q) d.regions (fun _ _ ↦ 1) x = .trivial N C.size q := by
  have ht := d.regions.isChainParameters (P := d.P.toOperationParams) (𝒳 := d.components)
    (t := x.2) (κ := κ) fun i c ↦ ((norm_le_pi_norm (x.2 i) c).trans
      (norm_le_pi_norm x.2 i)).trans_lt ((mem_ball_zero_iff.1 hx).trans_le hr)
  rw [thirdArgument, AreSmallOld.chainArgument_trivial H ha hs hd hf ht hγ hE]
  exact TermArgument.gauge_one_trivial q

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The conclusion of Core `prop:membership-operation` holds at the trivial pair**, for the
concrete classes of the constructions, the scale `j ≤ n` and an admissible set `S` in the reading
set of the chain which misses the treated components. -/
theorem hasThirdPairs_trivial (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd) {j : ℕ} (hj : j ≤ n)
    {S : Finset (Site C.size)} {Pp : PairSpaceParams N C G} {Ds : ℕ → Set (Finset (Site C.size))}
    {Rr : EvaluationRadii} (hS : S ∈ Ds j)
    (hY : (C.pi n ℓ.ord_le).unionSites d.regions.pair ∈ Ds n) (hSd : S ⊆ d.readSites)
    (hdis : Disjoint S (ℓ.treatedRegion d.components)) {U : Set V} :
    HasThirdPairs (fun _ : V ↦ .trivial N ℓ K) d.small d.rotation d.s 𝒵 E
      (fun _ ↦ .trivial ℓ _ _ q) d.regions U r (fun _ _ ↦ 1) j S Pp Ds Rr A.classes where
  isDefinedAt _ _ u hu := by
    have ht := d.regions.isChainParameters (P := d.P.toOperationParams) (𝒳 := d.components)
      (t := u) (κ := κ) fun i c ↦ ((norm_le_pi_norm (u i) c).trans
        (norm_le_pi_norm u i)).trans_lt ((mem_ball_zero_iff.1 hu).trans_le hr)
    constructor
    · rw [LeftBehindPoint.componentFields_trivial]
      exact AreSmallOld.isRegionDefined_one H ha hs (by norm_num) ht hγ hE
    · rw [LeftBehindPoint.componentFields_trivial]
      exact AreSmallOld.areRegionFrames_one H ha hs
  analyticOnNhd := ((analyticOnNhd_const (v := (PairOn.trivial : PairOn N S).toAmbient)).congr
    (isOpen_univ.prod isOpen_ball) fun x hx ↦ by
      rw [d.thirdArgument_trivial H ha hs hd hf hγ hE hr q hx.2]
      rfl).mono (Set.prod_mono_left (Set.subset_univ U))
  mem x hx := by
    rw [d.thirdArgument_trivial H ha hs hd hf hγ hE hr q hx.2, TermArgument.pairOn_trivial]
    exact ℓ.trivial_mem_operationChainPairs hj hY hS
      (fun l _ ↦ (d.small.Ω_subset_chainOldΩ l).trans (chainOldΩ_subset_chainNewΩ l))
      (d.trivial_mem_chains ho hb hSd hdis)

/-- **A term is read at the third pairs over the trivial pair** (Core `def:term-pieces`(iii)), for
a class `𝒜` which has the constant families and a condition `𝔯` on the rotation and the boundary
field which the trivial argument satisfies. -/
theorem isThirdReading_trivial (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    [FiniteDimensional ℂ V] {T : TermAction N C Q} {D : DensityCouplings N C} {i : TermIndex C}
    (hi : i.order ≤ n) {Pp : PairSpaceParams N C G} {Ds : ℕ → Set (Finset (Site C.size))}
    {Rr : EvaluationRadii} (hS : T.termSites ℓ i ∈ Ds i.order)
    (hY : (C.pi n ℓ.ord_le).unionSites d.regions.pair ∈ Ds n)
    (hSd : T.termSites ℓ i ⊆ d.readSites)
    (hdis : Disjoint (T.termSites ℓ i) (ℓ.treatedRegion d.components)) {U : Set V}
    {𝒜 : Set (PolydiscFamily (TermArgument N C.size Q))}
    (h𝒜 : ∀ φ : PolydiscFamily (TermArgument N C.size Q),
      (∀ w ∈ φ.domain, φ.toFun w = .trivial N C.size q) → φ ∈ 𝒜)
    {𝔯 : TermIndex C → TermArgument N C.size Q → Prop}
    (h𝔯 : i.ReadsFields → 𝔯 i (.trivial N C.size q)) :
    IsThirdReading (fun _ : V ↦ .trivial N ℓ K) d.small d.rotation d.s 𝒵 E
      (fun _ ↦ .trivial ℓ _ _ q) d.regions U r (fun _ _ ↦ 1) T D i 𝒜
      (T.termArguments ℓ i (ℓ.operationPairs Pp Ds Rr A.classes i.order _) 𝔯) 0 q := by
  have h x (hx : x ∈ U ×ˢ ball 0 r) := d.thirdArgument_trivial (V := V) (K := K) (r := r) (x := x)
    H ha hs hd hf hγ hE hr q hx.2
  have hO : IsOpen ((Set.univ : Set V) ×ˢ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r) :=
    isOpen_univ.prod isOpen_ball
  refine (d.hasThirdPairs_trivial H ha hs hd hf hγ hE hr q ho hb hi hS hY hSd hdis).isThirdReading
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun hF x hx ↦ (h x hx) ▸ h𝔯 hF)
    ⟨_, (Module.finBasis ℂ _).equivFunL, fun c ρ hc ↦ h𝒜 _ fun w hw ↦ h _ (hc hw)⟩
    fun x _ ↦ T.isFamilyInvariantAt_one D ℓ i _
  · exact ((analyticOnNhd_const (v := fun _ ↦ 1)).congr hO fun x hx ↦ by
      rw [d.thirdArgument_trivial H ha hs hd hf hγ hE hr q hx.2]
      rfl).mono (Set.prod_mono_left (Set.subset_univ U))
  · exact ((analyticOnNhd_const (v := 0)).congr hO fun x hx ↦ by
      rw [d.thirdArgument_trivial H ha hs hd hf hγ hE hr q hx.2]
      rfl).mono (Set.prod_mono_left (Set.subset_univ U))

end Domains

/-- **The hypotheses on the third pairs hold together** (Core `cor:left-behind-pairs`,
`prop:membership-operation`) for the empty family of components: at a label with `W⁺` the whole
torus there is a centre such that, for all supplied families of the parameter operators
(`Label.exists_chainFamilies`), all sets of parameters and every term of a scale `i ≤ n` whose set
is admissible, the chain on the whole torus over the trivial pair has third pairs of the kind (ii)
for the concrete classes, and the term is read at them. -/
theorem exists_isThirdReading_torus [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    (hW : ℓ.supportPlus = univ) (P : ROperationParams) (hn : P.depth < n) (hL : 28 ≤ C.L)
    (st : StageNumbers C G) (hst : st.toBoundaryParams = A.boundary)
    (ha : 0 ≤ st.cubeTest.a₀v) {Pp : PairSpaceParams N C G}
    {Ds : ℕ → Set (Finset (Site C.size))} {Rr : EvaluationRadii} (hDs : univ ∈ Ds n)
    (T : TermAction N C Q) (D : DensityCouplings N C) (q : Q) :
    ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G st.cubeTest.hG,
      ∀ {κ r γ : ℝ} {L₀ : ℕ} {W : LocalisationWalkConstants L₀}
        (E : ChainFamilies (torus A ℓ hW P hn hL st hst).small hL st.toBoundaryParams κ),
        0 < γ → E.IsSupplied W γ → r ≤ Real.exp κ → ∀ (U : Set V) (i : TermIndex C),
        i.order ≤ n → T.termSites ℓ i ∈ Ds i.order →
          HasThirdPairs (fun _ : V ↦ .trivial N ℓ K) (torus A ℓ hW P hn hL st hst).small
            (fun _ ↦ 1) 0 𝒵 E (fun _ ↦ .trivial ℓ _ _ q) ⟨univ, univ, univ, univ⟩ U r
            (fun _ _ ↦ 1) i.order (T.termSites ℓ i) Pp Ds Rr A.classes ∧
          IsThirdReading (fun _ : V ↦ .trivial N ℓ K) (torus A ℓ hW P hn hL st hst).small
            (fun _ ↦ 1) 0 𝒵 E (fun _ ↦ .trivial ℓ _ _ q) ⟨univ, univ, univ, univ⟩ U r
            (fun _ _ ↦ 1) T D i Set.univ (T.termArguments ℓ i
              (ℓ.operationPairs Pp Ds Rr A.classes i.order _) fun _ A ↦ A.rotation = 1 ∧
                A.boundary = 0) 0 q := by
  let d := torus A ℓ hW P hn hL st hst
  let 𝒵 : ℓ.BodyCentre P.toOperationParams G st.cubeTest.hG :=
    { chain := ⟨1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1, 1, 1⟩
      label := fun _ ↦ ⟨1, fun _ _ ↦ 0, fun _ ↦ 1, 1, 1⟩
      box := fun _ ↦ ⟨1, 1, 1, 1, 1, 1, 1⟩
      full := ⟨1, 1, 1, 1⟩
      free := ⟨1, 1, 1, 1⟩ }
  have H : 𝒵.IsTrivial d.small d.hL d.stages d.s :=
    { base := rfl
      boxField := rfl
      cutReference := rfl
      field₃ := rfl
      field₂ := rfl
      label_data := fun _ h ↦ (notMem_empty _ h).elim
      label_field := fun _ h ↦ (notMem_empty _ h).elim
      box_outer := fun _ h ↦ (notMem_empty _ h).elim
      box_field := fun _ h ↦ (notMem_empty _ h).elim
      outerRadius_nonneg := fun _ h ↦ (notMem_empty _ h).elim
      freeData := fun _ h ↦ (notMem_empty _ h).elim }
  have he : (C.pi n ℓ.ord_le).unionSites d.regions.pair = univ := CubeGrid.unionSites_univ
  refine ⟨𝒵, fun E hγ hE hr U i hi hS ↦ ?_⟩
  have hSd : T.termSites ℓ i ⊆ d.readSites := (subset_univ _).trans he.ge
  have hdis := disjoint_treatedRegion_torus A ℓ hW P hn hL st hst (T.termSites ℓ i)
  exact ⟨
    d.hasThirdPairs_trivial H ha le_rfl rfl rfl hγ hE hr q ho hb hi hS (he.symm ▸ hDs) hSd hdis,
    d.isThirdReading_trivial H ha le_rfl rfl rfl hγ hE hr q ho hb hi hS (he.symm ▸ hDs) hSd hdis
      (fun _ _ ↦ Set.mem_univ _) fun _ ↦ ⟨rfl, rfl⟩⟩

end ConstructionChain

end CoreLean.WilsonLoop
