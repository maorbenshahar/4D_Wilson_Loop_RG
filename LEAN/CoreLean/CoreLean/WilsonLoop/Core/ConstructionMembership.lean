module

public import CoreLean.WilsonLoop.Core.ConstructionMembershipFrames
public import CoreLean.WilsonLoop.Core.ConstructionMembershipBase
public import CoreLean.WilsonLoop.Core.MembershipChain
public import CoreLean.WilsonLoop.Core.DeepMembership

/-!
# The third configuration belongs to the constructions

Core `def:evaluation-pairs`(ii) and `prop:membership-moves`(i).
`IsThird.mem_chains` supplies the class witness. The numerical input to
`IsThird.isConstructionPair` is the explicit condition with `chainBounds`,
the bounds in the conclusion of `ChainEstimates.membership_chain`.
It yields kind (ii) with zero move at both radii and the scaled conditions
strictly below the order of the operation.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {P : PairSpaceParams N C G} {𝒟 : ℕ → Set (Finset (Site C.size))}
  {R : EvaluationRadii} {𝓚 : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
  {Ω Ω' : ℕ → Finset (Site C.size)} {j n : ℕ} {X Y : Finset (Site C.size)}
  {q : PairOn N Y} {U : SupportField G Y} {B : Form1 N C.size}
  {p : PairOn N X} {V : SupportField G X}

/-- Use the bounds of Core `prop:membership-chain` at a reading of the
operation. At equality the box bound is the unscaled one. Below the order
the same formation witnesses the smaller set of `def:evaluation-pairs`. -/
theorem IsConstructionPair.chain_of_mem
    (h : IsConstructionPair P 𝒟 R 𝓚 o κ Ω' n Y q U B)
    (hs : HasScaledConditions P Ω' R κ n q U B) (ho : (n : ℕ∞) < o)
    (hm : (p, V) ∈ 𝓚.chain Ω' n Y q U B X)
    (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ Ω' i) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j p V) :
    IsConstructionPair P 𝒟 R 𝓚 n .chain Ω j X p V 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j p V 0) := by
  have hp : HasExplicitConditions P Ω (R.plusBounds P.β j) j p V := by
    unfold EvaluationRadii.chainBounds at he
    split at he
    · exact he.plusBounds_of_scaledBounds
    · exact he
  have hf : IsFormedAt P 𝒟 R Ω' Ω n j (p.restrict Subset.rfl)
      (restrict X (V.extend 1)) := by
    rw [PairOn.restrict_self, restrict_extend]
    exact ⟨hj, hl, hx, hp⟩
  have hq := IsConstructionPair.chain h hs ho hm Subset.rfl hf
  rw [PairOn.restrict_self, restrict_extend] at hq
  refine ⟨hq, fun hlt ↦ ⟨?_, fun hk ↦ ?_⟩⟩
  · rwa [EvaluationRadii.chainBounds, ite_eq_left hlt] at he
  · rcases hk with h | h <;> cases h

namespace ConstructionChain

variable [CompactSpace G.carrier] {A : ConstructionNumbers C G}
  {ℓ : Label C n} {d : ConstructionChain A ℓ} {f : d.Fields}
  {W₂ W₁ : Config N C.size} {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : ThirdPairData N C.toScales} {F : GField G C.size}

local notation "Ωₙ" => DomainSeq.Ω (d.small.chainNewSeq d.hL)

/-- The label condition in `IsFormedAt` follows from containment in the
old label and the two inclusions of Core `lem:chain-sequences`(i). -/
theorem subset_new (d : ConstructionChain A ℓ) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) :
    ∀ i ≤ j, Ω i ⊆ (d.small.chainNewSeq d.hL).Ω i :=
  fun i hi ↦ (hl i hi).trans ((d.small.Ω_subset_chainOldΩ i).trans
    (chainOldΩ_subset_chainNewΩ i))

namespace Fields

/-- All four ordinary readings, including the first and second frames,
belong to the concrete class of Core `def:evaluation-pairs`(ii). -/
theorem IsOver.mem_chains (h : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hp : (p, V) ∈ f.readings W₂ W₁ k₁ X) :
    (p, V) ∈ A.chains Ωₙ n Y q U B X :=
  ⟨ℓ, d, rfl, hy, .inl ⟨f, W₂, W₁, k₁, h, hp⟩⟩

/-- Core `def:evaluation-pairs`(ii) for the three frames of a based chain
and every allowed real transform. -/
theorem IsOver.isConstructionPair (h : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hp : (p, V) ∈ f.readings W₂ W₁ k₁ X)
    (hq : IsConstructionPair P 𝒟 R A.classes o κ Ωₙ n Y q U B)
    (hs : HasScaledConditions P Ωₙ R κ n q U B) (ho : (n : ℕ∞) < o)
    (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j p V) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X p V 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j p V 0) :=
  hq.chain_of_mem hs ho (h.mem_chains hy hp) hj (d.subset_new hl) hx he

namespace IsThird

/-- The third pair with `U_R` of Core `prop:third-pair` belongs to the
chain class, whether the reading meets the closed neighbourhood or misses
it. Only the extra layer of a finer third domain can need `hc`. -/
theorem mem_chains (h : f.IsThird W₁ k₁ D) (hb : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites) :
    (D.pair A.boundary.hG X, restrict X F) ∈ A.chains Ωₙ n Y q U B X := by
  obtain ⟨W, hw, hp⟩ := h.restrict_reading hb hc hF
    (mem_currentOrbit (C := C) A.boundary.hG D.config (restrict X F)) hr Subset.rfl
  rw [PairOn.restrict_self, restrict_extend] at hp
  exact hw.mem_chains hy hp

/-- **Core `prop:membership-moves`(i), the formation.** Given the explicit
conditions of the estimate, the third pair of the operation has kind (ii)
at `ρ⁺` for `j = n`, and also at `θρ` for `j < n`. The order index of
the argument excludes every previous chain of order at most `n`. -/
theorem isConstructionPair (h : f.IsThird W₁ k₁ D) (hb : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites)
    (hq : IsConstructionPair P 𝒟 R A.classes o κ Ωₙ n Y q U B)
    (hs : HasScaledConditions P Ωₙ R κ n q U B) (ho : (n : ℕ∞) < o)
    (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j
      (D.pair A.boundary.hG X) (restrict X F)) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X
        (D.pair A.boundary.hG X) (restrict X F) 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j (D.pair A.boundary.hG X) (restrict X F) 0) :=
  hq.chain_of_mem hs ho (h.mem_chains hb hy hc hF hr) hj (d.subset_new hl) hx he

/-- Transfer (E1)–(E4) to the original far frame (last sentence of Core
`prop:membership-moves`). Its continuation need only have Lie-valued
current on boundary bonds. The equations in (E4) use interior bonds. -/
theorem frame_explicit_of_far (h : f.IsThird W₁ k₁ D)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites) (hd : Disjoint X d.nearSites)
    {bd : LayerBounds} (hj : j ≤ C.k)
    (he : HasExplicitConditions P Ω bd j (D.pair A.boundary.hG X) (restrict X F))
    (hm : ∀ b ∈ bondsIn X, b ∉ innerBondsIn X →
      current (C.spacing 0) A.boundary.hG W₁ b.1 b.2 ∈ G.lieC) :
    HasExplicitConditions P Ω bd j (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X W₁)
      (restrict X f.centre.chain.base) := by
  obtain ⟨p, ⟨u, hu⟩, hp⟩ := h.far_frame hF hr hd
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hu
  rw [h₁] at hp
  have hg := he.gauge hj u⁻¹
  rw [h₂, SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at hg
  have hq := hp.gauge (fun x ↦ (↑(u⁻¹ x) : (Matrix (Fin N) (Fin N) ℂ)ˣ))
  rw [PairOn.gauge_gauge] at hq
  have hi : (fun x ↦ (↑(u⁻¹ x) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) *
      (fun x ↦ (↑(u x) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 := by
    funext x
    exact inv_mul_cancel _
  rw [hi, PairOn.gauge_one] at hq
  obtain ⟨A', K, hK⟩ := hg
  refine ⟨A', K, hK.congr_pair hq.symm fun b ↦ ?_⟩
  by_cases hbi : b.1 ∈ innerBondsIn X
  · rw [← hq.2 b hbi]
    exact hK.J_mem b
  exact hm _ b.2 hbi

/-- Apply the conclusion of `ChainEstimates.membership_chain` directly to
the operation (Core `prop:membership-moves`(i)). The three identifications
are on the configuration, current and gauge field of `prop:third-pair`.
No prior membership of a chain reading is required. -/
theorem of_estimates (h : f.IsThird W₁ k₁ D) (hb : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hr : X ⊆ d.readSites) (hq : IsConstructionPair P 𝒟 R A.classes o κ Ωₙ n Y q U B)
    (hs : HasScaledConditions P Ωₙ R κ n q U B) (ho : (n : ℕ∞) < o)
    (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j)
    {S O Z T K L : Finset (Site C.size)} {E : ChainEstimates P X S O Z T K L}
    (hR : EqOnBondsIn X E.R D.config)
    (hJ : EqOnBondsIn X E.J (current (C.spacing 0) A.boundary.hG D.config))
    (hV : E.V = D.gaugeField) {H : SecondEntryForms N C.size}
    (he : IsLayerPairRep C G P.βd P.Br Ω j (R.chainBounds P.β n j)
      (PairOn.ofConfig X E.R E.J) E.support E.A H) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X (D.pair A.boundary.hG X) E.support 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j (D.pair A.boundary.hG X) E.support 0) := by
  have heq : PairOn.ofConfig X E.R E.J = D.pair A.boundary.hG X := by
    ext b : 2
    · exact hR b.1 b.2
    · exact hJ b.1 b.2
  rw [heq] at he
  let F : GField G C.size := fun μ x ↦ ⟨_, E.real μ x⟩
  exact h.isConstructionPair hb hy hc (F := F) hV hr hq hs ho hj hl hx ⟨_, _, he⟩

/-- The far frame itself in Core `prop:membership-moves`(i). Only the
Lie algebra condition on the continuation is read outside the interior. -/
theorem isConstructionPair_frame (h : f.IsThird W₁ k₁ D) (hb : f.IsOver q U B W₂ W₁ k₁)
    (hy : (C.pi n ℓ.ord_le).unionSites d.regions.pair = Y)
    (hF : F.toConfig = D.gaugeField) (hr : X ⊆ d.readSites) (hd : Disjoint X d.nearSites)
    (hq : IsConstructionPair P 𝒟 R A.classes o κ Ωₙ n Y q U B)
    (hs : HasScaledConditions P Ωₙ R κ n q U B) (ho : (n : ℕ∞) < o)
    (hj : j ≤ n) (hl : ∀ i ≤ j, Ω i ⊆ ℓ.Ω i) (hx : X ∈ 𝒟 j)
    (he : HasExplicitConditions P Ω (R.chainBounds P.β n j) j
      (D.pair A.boundary.hG X) (restrict X F))
    (hm : ∀ b ∈ bondsIn X, b ∉ innerBondsIn X →
      current (C.spacing 0) A.boundary.hG W₁ b.1 b.2 ∈ G.lieC) :
    IsConstructionPair P 𝒟 R A.classes n .chain Ω j X
        (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X W₁) (restrict X f.centre.chain.base) 0 ∧
      (j < n → HasScaledConditions P Ω R .chain j
        (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X W₁) (restrict X f.centre.chain.base) 0) :=
  hb.isConstructionPair hy (.inr (.inr (.inl ⟨hr, hd, mem_currentOrbit ..⟩))) hq hs ho hj hl hx
    (h.frame_explicit_of_far hF hr hd (hj.trans ℓ.ord_le) he hm)

end IsThird

end Fields

end ConstructionChain

end CoreLean.WilsonLoop
