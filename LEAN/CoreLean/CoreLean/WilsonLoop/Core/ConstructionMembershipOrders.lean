module

public import CoreLean.WilsonLoop.Core.ConstructionMembership
public import CoreLean.WilsonLoop.Core.ConstructionPairRestrict

/-!
# Strict decrease of the orders of the chains

Core `def:evaluation-pairs`(ii)–(v), `prop:membership-moves`(i) and the
first paragraph of the proof of `prop:membership-operation`.
The index `o` of a formation is its least chain order, or `⊤` at a root.
It stays unchanged through all steps and real transforms. The scale
can equal that order, so exclusion of the same order matters.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {P : PairSpaceParams N C G} {𝒟 : ℕ → Set (Finset (Site C.size))}
  {R : EvaluationRadii} {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
  {Ω Ω' : ℕ → Finset (Site C.size)} {i j n : ℕ} {X Y T : Finset (Site C.size)}
  {q : PairOn N Y} {U : SupportField G Y} {B : Form1 N C.size}

namespace IsConstructionPair

/-- No chain in a formation has order below its scale. In kind (iii)
even equality is impossible, since the argument of a move is a pair
at the next higher scale (Core `def:evaluation-pairs`). -/
theorem order_bounds (h : IsConstructionPair P 𝒟 R 𝓚 o κ Ω n Y q U B) :
    (n : ℕ∞) ≤ o ∧ (κ = .moved → (n : ℕ∞) < o) := by
  induction h with
  | trivial | minimiser => exact ⟨le_top, nofun⟩
  | chain _ _ _ _ _ hf => exact ⟨ENat.natCast_le_natCast.2 hf.le, nofun⟩
  | step _ _ _ _ hs hf ih =>
    refine ⟨(ENat.natCast_le_natCast.2 (hf.le.trans hs.le)).trans ih.1, ?_⟩
    intro he
    cases hs with
    | moved => exact (ENat.natCast_lt_natCast.2 (Nat.lt_succ_of_le hf.le)).trans_le ih.1
    | freeField | twisted => cases he
  | gauge _ _ ih => exact ih

/-- Core `prop:membership-operation`. At the scale of the argument, ruling
out a previous chain of the same order suffices for strict decrease. -/
theorem lt_order_iff (h : IsConstructionPair P 𝒟 R 𝓚 o κ Ω n Y q U B) :
    (n : ℕ∞) < o ↔ (n : ℕ∞) ≠ o :=
  lt_iff_le_and_ne.trans (and_iff_right h.order_bounds.1)

/-- Restriction from any strictly higher scale gives an argument eligible
for a new chain at `n`, keeping both its scaled conditions and the order
index of its entire formation (Core `def:evaluation-pairs`(ii),(iii)). -/
theorem restrict_for_chain (h : IsConstructionPair P 𝒟 R 𝓚 o κ Ω' (i + 1) Y q U B)
    (hn : n ≤ i) (ht : T ⊆ Y) (hl : ∀ l ≤ n, Ω l ⊆ Ω' l) (hd : T ∈ 𝒟 n)
    (he : HasExplicitConditions P Ω (R.scaledBounds P.β n) n
      (q.restrict ht) (restrict T (U.extend 1))) :
    IsConstructionPair P 𝒟 R 𝓚 o .moved Ω n T (q.restrict ht) (restrict T (U.extend 1)) B ∧
      HasScaledConditions P Ω R .moved n (q.restrict ht) (restrict T (U.extend 1)) B ∧
      (n : ℕ∞) < o := by
  have hm := h.restrict_of_le hn ht hl hd he.plusBounds_of_scaledBounds
  exact ⟨hm, ⟨he, fun hk ↦ by rcases hk with h | h <;> cases h⟩, hm.order_bounds.2 rfl⟩

end IsConstructionPair

variable [CompactSpace G.carrier] {A : ConstructionNumbers C G} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {W₂ W₁ : Config N C.size}
  {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : ThirdPairData N C.toScales} {F : GField G C.size}

local notation "Ωₙ" => DomainSeq.Ω (d.small.chainNewSeq d.hL)

/-- The operation of order `n` over a restricted argument, as in Core
`prop:membership-moves`(i). Neither the order condition nor the class of
the new pair is required of the caller. -/
theorem ConstructionChain.Fields.IsThird.of_restriction (h : f.IsThird W₁ k₁ D)
    (hq : IsConstructionPair P 𝒟 R A.classes o κ Ω' (i + 1) Y q U B)
    (hn : n ≤ i) (ht : T ⊆ Y) (hΩ : ∀ l ≤ n, Ωₙ l ⊆ Ω' l) (htd : T ∈ 𝒟 n)
    (ha : HasExplicitConditions P Ωₙ (R.scaledBounds P.β n) n
      (q.restrict ht) (restrict T (U.extend 1)))
    (hb : f.IsOver (q.restrict ht) (restrict T (U.extend 1)) B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = T)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites)
    (hj : j ≤ n) (hl : ∀ l ≤ j, Ω l ⊆ ℓ.Ω l) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j
      (D.pair A.boundary.hG X) (restrict X F)) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X
        (D.pair A.boundary.hG X) (restrict X F) 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j (D.pair A.boundary.hG X) (restrict X F) 0) := by
  obtain ⟨hm, hs, ho⟩ := hq.restrict_for_chain hn ht hΩ htd ha
  exact h.isConstructionPair hb hy hc hF hr hm hs ho hj hl hx he

/-- The operation at the evaluated link maps on the ordinary grid.
Core `def:evaluation-pairs`(ii) and `prop:membership-moves`(i). The chain
condition follows from the exclusion of the same order in the given
formation. The gauge group inclusion comes from `prop:third-pair`. -/
theorem ConstructionChain.Fields.AtCentres.isConstructionPair
    {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg t : ℝ} {Cβ : ℝ → ℝ}
    {M₁ M₂ M₃ : LinkMaps N C.toScales G} {τ₁ τ₂ τ₃ s₁ s₂ s₃ : ℝ}
    {J₁ J₂ J₃ : LinkArgument N C.toScales}
    (h : f.AtCentres q B ν ϑf ϑ (M₁.eval τ₁ s₁ J₁) (M₂.eval τ₂ s₂ J₂)
      (M₃.eval τ₃ s₃ J₃) k₁)
    (hgrid : d.regions.first = d.readSites) (hsmall : Cfl * ϑcol < 1 / 4)
    (H : d.small.IsBasedLinkChain d.hL d.stages A.boundary.hr A.boundary.hG ν
      ϑcol ϑf ϑ Cl Cfl cg Cβ d.reading d.regions.second d.regions.third f.centre.chain
      (M₁.eval τ₁ s₁ J₁) (M₂.eval τ₂ s₂ J₂) (M₃.eval τ₃ s₃ J₃) t)
    (ht : f.IsThird (M₁.eval τ₁ s₁ J₁).representative k₁ D)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites)
    (hq : IsConstructionPair P 𝒟 R A.classes o κ Ωₙ n Y q (restrict Y f.centre.chain.base) B)
    (hs : HasScaledConditions P Ωₙ R κ n q (restrict Y f.centre.chain.base) B)
    (hne : (n : ℕ∞) ≠ o) (hj : j ≤ n) (hl : ∀ l ≤ j, Ω l ⊆ ℓ.Ω l) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j
      (D.pair A.boundary.hG X) (restrict X F)) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X
        (D.pair A.boundary.hG X) (restrict X F) 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j (D.pair A.boundary.hG X) (restrict X F) 0) := by
  obtain ⟨_, _, _, _, _, hG⟩ := ht.frame_data
  have hb := h.isOver hG hsmall (T := d.reading) hgrid H
  refine ht.isConstructionPair hb hy ?_ hF hr hq hs (hq.lt_order_iff.2 hne) hj hl hx he
  intro b h₁ h₂
  exact (h₂ (hgrid ▸ h₁)).elim

/-- A concrete formation at the trivial pair (Core `def:plain-chain`,
`def:evaluation-pairs`(ii)). In particular `j = n` is possible with
least order exactly `n`, even for a pair which also has a root formation. -/
theorem ConstructionNumbers.exists_trivial_chain (A : ConstructionNumbers C G)
    (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd)
    (ℓ : Label C n) (hW : ℓ.supportPlus = univ) (π : ROperationParams)
    (hn : π.depth < n) (hL : 28 ≤ C.L) (st : StageNumbers C G)
    (hst : st.toBoundaryParams = A.boundary) (hj : j ≤ n) (hy : univ ∈ 𝒟 n) (hx : X ∈ 𝒟 j) :
    ∃ Ω, IsConstructionPair P 𝒟 A.radii A.classes n .chain Ω j X PairOn.trivial 1 0 ∧
      HasScaledConditions P Ω A.radii .chain j (PairOn.trivial : PairOn N X) 1 0 := by
  obtain ⟨Ω, hm⟩ := A.exists_trivial_mem_chains ho hb ℓ hW π hn hL st hst X
  have he {m : ℕ} {T : Finset (Site C.size)} :
      HasExplicitConditions P Ω (A.radii.scaledBounds P.β m) m (PairOn.trivial : PairOn N T) 1 :=
    ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩
  have ht : IsConstructionPair P 𝒟 A.radii A.classes ⊤ .minimiser Ω n univ PairOn.trivial 1 0 :=
    .trivial hy ℓ.ord_le
  refine ⟨Ω, (ht.chain_of_mem ⟨he, ?_⟩ (ENat.natCast_lt_top n) hm hj
    (fun _ _ ↦ subset_rfl) hx ?_).1, he, ?_⟩
  · intro hk
    rcases hk with h | h <;> cases h
  · unfold EvaluationRadii.chainBounds
    split
    · exact he
    · exact he.plusBounds_of_scaledBounds
  · intro hk
    rcases hk with h | h <;> cases h

end CoreLean.WilsonLoop
