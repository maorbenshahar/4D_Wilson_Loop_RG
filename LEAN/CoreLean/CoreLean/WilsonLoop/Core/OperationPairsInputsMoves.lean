module

public import CoreLean.WilsonLoop.Core.OperationPairsConclusion
public import CoreLean.WilsonLoop.Core.ThirdPairBaseChain
public import Mathlib.Data.List.Chain

/-!
# The base between operations — third frames and axial transformations

## Main statements

* `Stage.Over.of_currentOrbit` removes a simultaneous change of representative.
* `Stage.Over.atCentres` puts the third pair in the axial gauge of the next chain.
* `History.bases` identifies the base for every pair of adjacent operations.

## Implementation notes

`ConstructionChain.Fields.readings` also admits the first two frames. The plain
chain supplies another comparison reading. We keep these possibilities separate.
A restriction can lose contact with the exceptional set, so we record the domain
on which the choice of representative was made.

## References

Core `def:evaluation-pairs`(ii), `prop:third-pair-base`, `eq:third-base-centres`,
`prop:membership-through`(c), `prop:membership-operation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

open SupportField Blocks LatticeKappa SmallFieldBlocks

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {r p : Stage P D A} {s t : Level P D A} {l : List (Level P D A)}
  {Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
  {W V : Config N C.size} {F : GField G C.size}

/-- The base in (c) is unchanged up to the same real gauge on both
configurations, Core `def:evaluation-pairs`. -/
theorem Stage.Over.gauge (h : p.Over W V) (u : Site C.size → G.carrier) :
    p.Over (W.gauge fun x ↦ (u x : GLN)) (V.gauge fun x ↦ (u x : GLN)) := by
  obtain ⟨v, hw, hv⟩ := h
  refine ⟨v * u⁻¹, ?_, ?_⟩
  all_goals
    rw [Config.gauge_gauge]
    have he : (fun x ↦ ((v * u⁻¹) x : GLN)) * (fun x ↦ (u x : GLN)) =
        fun x ↦ (v x : GLN) := by
      funext x
      change (((v * u⁻¹) * u) x : GLN) = _
      rw [inv_mul_cancel_right]
    rwa [he]

/-- A simultaneous transform in a reading and the one accumulated in later
steps compose on the argument domain, even if it is strictly smaller. -/
theorem Stage.Over.of_currentOrbit (h : p.Over q.toConfig (U.extend 1).toConfig)
    (hx : p.place.X ⊆ Y)
    (ho : (q, U) ∈ currentOrbit (C := C) A.boundary.hG Y W (restrict Y F)) :
    p.Over W F.toConfig := by
  obtain ⟨u, hu⟩ := ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  obtain ⟨v, hw, hv⟩ := h
  let g := fun x ↦ (u x : GLN)
  let k := fun x ↦ (v x : GLN)
  have comp {B B' B'' : Config N C.size} (h₁ : EqOnBondsIn p.place.X B (B'.gauge k))
      (h₂ : EqOnBondsIn Y B' (B''.gauge g)) :
      EqOnBondsIn p.place.X B (B''.gauge fun x ↦ ((v * u) x : GLN)) := by
    have e := (h₂.mono hx).gauge (u := k) (v := k) (fun _ _ ↦ rfl)
    rw [Config.gauge_gauge] at e
    exact h₁.trans e
  refine ⟨v * u, comp hw ?_, comp hv ?_⟩
  · exact (PairOn.eqOnBondsIn_toConfig_gauge _ g).trans
      ((PairOn.toConfig_ofConfig W _).gauge (u := g) (v := g) (fun _ _ ↦ rfl))
  · exact (SupportField.eqOnBondsIn_extend_gauge _ u).trans
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict Y F 1).gauge
        (u := g) (v := g) (fun _ _ ↦ rfl))

local notation "𝔱" => TransportRule.mean C.toScales A.boundary.hr A.boundary.hG

/-- The choice of `u^♭` in `prop:third-pair-base` for the lower chain `t`,
including its prescribed values at every block centre. `h₀` is the continuation
of the real transformation of the third link in `eq:third-base-centres`. -/
structure AtCentres (s t : Level P D A) (Z : ThirdPairData N C.toScales)
    (h₀ u : Site C.size → G.carrier) (F : GField G C.size) : Prop where
  field : F.toConfig = Z.gaugeField
  transform : ∃ g : Site C.size → G.carrier,
    (∀ x, (g x : GLN) = Z.centreGauge
      (5 * C.L ^ A.boundary.eMc * C.L ^ s.op.P.oldOrder s.arg.place.j)
      (fun y ↦ (h₀ y : GLN)) x) ∧
    u = (t.op.small.chainNewSeq t.op.hL).axialGaugeAt 𝔱 A.boundary.hr g F
  centre : ∀ x, (u (bc (t.op.small.chainNewSeq t.op.hL).toDomSeq x) : GLN) =
    Z.centreGauge (5 * C.L ^ A.boundary.eMc * C.L ^ s.op.P.oldOrder s.arg.place.j)
      (fun y ↦ (h₀ y : GLN)) (bc (t.op.small.chainNewSeq t.op.hL).toDomSeq x)
  axial : (t.op.small.chainNewSeq t.op.hL).IsAxialGauge 𝔱 A.boundary.hr (F.gauge u)

variable {f : s.op.Fields} {W₁ : Config N C.size}
  {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Z : ThirdPairData N C.toScales}

/-- **The second kind in (c)**. The pair with the transformed current belongs
to the same readings and the base of the next argument is over that pair.
This works for every choice of the continued real transformation. -/
theorem Stage.Over.atCentres (h : t.arg.Over Z.config F.toConfig)
    (hf : F.toConfig = Z.gaugeField) (hz : f.IsThird W₁ k₁ Z)
    (hy : Y ⊆ s.op.readSites) (hn : (Y ∩ s.op.nearSites).Nonempty)
    (W₂ : Config N C.size) (h₀ : Site C.size → G.carrier) :
    ∃ u : Site C.size → G.carrier, AtCentres s t Z h₀ u F ∧
      t.arg.Over (Z.config.gauge fun x ↦ (u x : GLN)) (F.gauge u).toConfig ∧
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG Y
          (Z.config.gauge fun x ↦ (u x : GLN)), (restrict Y F).gauge u) ∈
        f.readings W₂ W₁ k₁ Y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hop⟩ := hz.operation
  obtain ⟨_, g, -, hg⟩ := hop.exists_gaugeField_and_centreGauge
    (5 * C.L ^ A.boundary.eMc * C.L ^ s.op.P.oldOrder s.arg.place.j) h₀
  let u := (t.op.small.chainNewSeq t.op.hL).axialGaugeAt 𝔱 A.boundary.hr g F
  refine ⟨u, ⟨hf, ⟨g, hg, rfl⟩, ?_, DomainSeq.isAxialGauge_gauge_axialGaugeAt g F⟩, ?_, ?_⟩
  · intro x
    unfold u
    rw [DomainSeq.axialGaugeAt_apply_bc]
    exact hg _
  · rw [GField.toConfig_gauge]
    exact h.gauge u
  · rw [PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ (fun x ↦ (u x).2)]
    obtain ⟨F', he, hm⟩ := hz.transformed_mem_readings (W₂ := W₂) hy hn u
    rwa [GField.toConfig_injective (he.trans hf.symm)] at hm

/-- The two choices in `prop:membership-through`(c), on the domain where the
third reading was made. Both use the actual witnesses at the earlier argument. -/
def ThirdBase (s t : Level P D A) (h₀ : Site C.size → G.carrier)
    (Y : Finset (Site C.size)) : Prop :=
  Y ⊆ s.op.readSites ∧ ∃ f : s.op.Fields, ∃ W₂ W₁ k₁,
    f.IsOver s.arg.q s.arg.U s.arg.B W₂ W₁ k₁ ∧
    ((Disjoint Y s.op.nearSites ∧ t.arg.Over W₁ f.centre.chain.base.toConfig) ∨
      ((Y ∩ s.op.nearSites).Nonempty ∧
        ∃ (Z : ThirdPairData N C.toScales) (F : GField G C.size) (u : Site C.size → G.carrier),
          f.IsThird W₁ k₁ Z ∧ AtCentres s t Z h₀ u F ∧
          t.arg.Over (Z.config.gauge fun x ↦ (u x : GLN)) (F.gauge u).toConfig ∧
          (PairOn.ofCurrent (C.spacing 0) A.boundary.hG Y
            (Z.config.gauge fun x ↦ (u x : GLN)), (restrict Y F).gauge u) ∈
              f.readings W₂ W₁ k₁ Y))

/-- Identify the two alternatives directly for a third reading supplied by
`prop:membership-through`. This is the case needed to append the lower chain
over the output of `membership_operation`. -/
theorem Defined.thirdBase {v : Values C G} (h : Defined s v)
    (hy : s.out.X ⊆ s.op.readSites) (ho : t.arg.Over v.W v.U.toConfig)
    (h₀ : Site C.size → G.carrier) : ThirdBase s t h₀ s.out.X := by
  obtain ⟨f, W₂, W₁, k₁, hf, -, hr⟩ := h
  refine ⟨hy, f, W₂, W₁, k₁, hf, ?_⟩
  rcases hr with ⟨hd, hw, hu⟩ | ⟨hn, Z, hz, hu, hw⟩
  · rw [hw, hu] at ho
    exact Or.inl ⟨hd, ho⟩
  · rw [hw] at ho
    obtain ⟨u, hc, hb, hp⟩ := ho.atCentres hu hz hy hn W₂ h₀
    exact Or.inr ⟨hn, Z, v.U, u, hz, hc, hb, hp⟩

/-- The other readings admitted by `def:evaluation-pairs`(ii) are not the
third configuration of the operation. Keep their actual bases as well. -/
def ComparisonBase (s t : Level P D A) : Prop :=
  (∃ f : s.op.Fields, ∃ W₂ W₁ k₁, f.IsOver s.arg.q s.arg.U s.arg.B W₂ W₁ k₁ ∧
    (t.arg.Over f.frames.first.config f.centre.chain.base.toConfig ∨
      t.arg.Over W₂ f.centre.chain.base.toConfig)) ∨
  ∃ z : s.op.Plain s.arg.q s.arg.U s.arg.B,
    Disjoint s.out.X (s.term.treatedRegion s.op.components) ∧
    t.arg.Over z.W₁ z.Z.base.toConfig

/-- An adjacent pair either uses a third reading on the output domain, or
the earlier formation used a comparison or restricted a near reading to a
far set. In the latter case the axial description holds on the original set. -/
def Between (h₀ : Level P D A → Site C.size → G.carrier) (s t : Level P D A) : Prop :=
  ThirdBase s t (h₀ s) s.out.X ∨ ComparisonBase s t ∨
    (¬s.Second ∧ ∃ Y, s.out.X ⊆ Y ∧ (Y ∩ s.op.nearSites).Nonempty ∧ ThirdBase s t (h₀ s) Y)

variable (h₀ : Level P D A → Site C.size → G.carrier)

/-- Read the orbit in a single step of `Moves`, on the bonds of the new
argument. No implication from the near test on a superset is used. -/
theorem Stage.Reads.between (h : s.arg.Reads s.op q U) (hx : s.out.X ⊆ Y)
    (ho : t.arg.Over q.toConfig (U.extend 1).toConfig) (hst : s.Before t) :
    Between h₀ s t := by
  have ht := hst.2.domain.trans hx
  rcases h with ⟨f, W₂, W₁, k₁, hf, hr⟩ | ⟨z, -, hd, hr⟩
  · rcases hr with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨hy, hd, hr⟩ | ⟨hy, hn, Z, F, hz, he, hr⟩
    · exact Or.inr (Or.inl (Or.inl ⟨f, W₂, W₁, k₁, hf, Or.inl (ho.of_currentOrbit ht hr)⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨f, W₂, W₁, k₁, hf, Or.inr (ho.of_currentOrbit ht hr)⟩))
    · exact Or.inl ⟨hx.trans hy, f, W₂, W₁, k₁, hf,
        Or.inl ⟨hd.mono_left hx, ho.of_currentOrbit ht hr⟩⟩
    · have near (X : Finset (Site C.size)) (hX : X ⊆ s.op.readSites)
          (hN : (X ∩ s.op.nearSites).Nonempty) : ThirdBase s t (h₀ s) X := by
        obtain ⟨u, hu, hb, hpair⟩ :=
          (ho.of_currentOrbit ht hr).atCentres he hz hX hN W₂ (h₀ s)
        exact ⟨hX, f, W₂, W₁, k₁, hf, Or.inr ⟨hN, Z, F, u, hz, hu, hb, hpair⟩⟩
      by_cases hs : s.Second
      · exact Or.inl (near _ (hx.trans hy) hs)
      · exact Or.inr (Or.inr ⟨hs, Y, hx, hn, near _ hy hn⟩)
  · exact Or.inr (Or.inl (Or.inr ⟨z, hd.mono_left hx, ho.of_currentOrbit ht hr⟩))

/-- Identify **every consecutive pair** of levels of `prop:membership-operation`,
including the final operation. The order comparison comes from the history. -/
theorem Moves.bases (h : Moves r l p) :
    ∀ t : Level P D A, p = t.arg → (l ++ [t]).Pairwise Level.Before →
      (l ++ [t]).IsChain (Between h₀) := by
  induction h with
  | first => intro t _ _; simp
  | @next l p s prev Y q U read hx ho ih =>
    rintro t rfl h
    obtain ⟨hp, -, hall⟩ := List.pairwise_append.mp h
    rw [List.append_assoc, List.singleton_append]
    exact List.isChain_append_cons_cons.mpr
      ⟨ih s rfl hp, read.between h₀ hx ho (hall s (by simp) t (by simp)), by simp⟩

/-- Every sequence of moves up to the first operation preserves the root
base, including when no later operation is appended. -/
theorem Moves.root (h : Moves r l p) :
    ∀ t : Level P D A, p = t.arg → ∀ s ∈ (l ++ [t]).head?,
      s.arg.Over r.q.toConfig (r.U.extend 1).toConfig := by
  induction h with
  | first h =>
    rintro t rfl
    simpa using h
  | @next l _ s _ _ _ _ _ _ _ ih =>
    intro t _
    cases l <;> exact ih s rfl

/-- **The bases in (c)** along the formation from the root. After the first
chain the conclusion distinguishes third readings and comparison readings. -/
theorem History.bases (h : History r l t.arg) :
    (∀ s ∈ (l ++ [t]).head?, s.arg.Over r.q.toConfig (r.U.extend 1).toConfig) ∧
      (l ++ [t]).IsChain (Between h₀) :=
  ⟨h.moves.root t rfl, h.moves.bases h₀ t rfl h.prefix.append.ordered⟩

end CoreLean.WilsonLoop.OperationPairs
