module

public import CoreLean.WilsonLoop.Core.ConstructionMembershipThird

/-!
# Reading the third pair in the gauge of a lower chain

Core `def:evaluation-pairs`(ii), `prop:third-pair-base`.
The real gauge is chosen once from the fixed data of the family and
the new sequence of the next operation. Restriction may change the
reading from the glued pair to the frame even for this gauge.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {n : ℕ} {ℓ : Label C n}
  {d : ConstructionChain A ℓ} {f : d.Fields} {W₂ W₁ : Config N C.size}
  {k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : ThirdPairData N C.toScales} {X Y T : Finset (Site C.size)} {F : GField G C.size}
  {q : PairOn N Y} {U : SupportField G Y} {B : Form1 N C.size}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ConstructionChain.Fields.IsThird

/-- Restrict any simultaneous real transform of `(R, 𝕁_R)`, retaining a
frame over the same argument (Core `def:evaluation-pairs`(ii)). On the finer
grid the third configuration is also identified on the extra layer. -/
theorem restrict_reading (h : f.IsThird W₁ k₁ D) (ho : f.IsOver q U B W₂ W₁ k₁)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hF : F.toConfig = D.gaugeField) {p : PairOn N T} {V : SupportField G T}
    (hp : (p, V) ∈ currentOrbit (C := C) A.boundary.hG T D.config (restrict T F))
    (ht : T ⊆ d.readSites) (hx : X ⊆ T) :
    ∃ W, f.IsOver q U B W₂ W k₁ ∧
      (p.restrict hx, restrict X (V.extend 1)) ∈ f.readings W₂ W k₁ X := by
  by_cases hd : Disjoint X d.nearSites
  · exact ⟨_, h.isOver_continuation ho hc, h.restrict_of_far hF hp ht hx hd⟩
  exact ⟨_, ho, .inr (.inr (.inr ⟨hx.trans ht, not_disjoint_iff_nonempty_inter.1 hd,
    D, F, h, hF, currentOrbit_restrict hp hx⟩))⟩

/-- Core `eq:third-pair-base`. The configuration is `R^{u^♭}`, the second
entry is its current, and the gauge field is `U_R^{u^♭}` in both cases of
the reading rule. This holds for every real transformation. -/
theorem gauge_reading (h : f.IsThird W₁ k₁ D) (ho : f.IsOver q U B W₂ W₁ k₁)
    (hc : ∀ b ∈ bondsIn d.regions.first, b ∉ bondsIn d.readSites →
      D.third b.1 b.2 = f.c₁ b.1 b.2)
    (hF : F.toConfig = D.gaugeField) (hx : X ⊆ d.readSites) (u : Site C.size → G.carrier) :
    ∃ W, f.IsOver q U B W₂ W k₁ ∧
      (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X (D.config.gauge fun x ↦ u x),
        restrict X (F.gauge u)) ∈ f.readings W₂ W k₁ X := by
  have hp := currentOrbit_gauge (mem_currentOrbit (C := C) A.boundary.hG D.config
    (restrict X F)) u
  have he := h.restrict_reading ho hc hF hp hx Subset.rfl
  rw [PairOn.restrict_self, restrict_extend] at he
  rw [PairOn.ofCurrent_gauge_of_mem_carrier _ _ _ (fun x ↦ (u x).2)]
  exact he

end ConstructionChain.Fields.IsThird

/-- Core `prop:third-pair-base`, the gauge used in `IsThirdPairFamily.exists_isChainBase`.
Both `s` and `u^♭` are fixed before the parameter. The resulting pair is a reading
over the original argument whenever the family is evaluated at its chain fields.
The choice and the reading work for any second sequence. -/
theorem Label.IsThirdPairFamily.exists_lowerGauge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q sℝ : Set E} {c : E → Config N C.size} {k w : E → Site C.size → GLN}
    {a : E → Form1 N C.size} {h₀ : Site C.size → G.carrier}
    {β β' t e eb α₀ r a₀v ε : ℝ} {V : Config N C.size} {Z : MinimiserCentre G C.toScales}
    (hf : ℓ.IsThirdPairFamily d.P d.components d.reading A.boundary T
      β β' t e eb α₀ r a₀v ε V Z h₀ D Q sℝ c k w a) (hq : Q.Nonempty)
    {m R : ℕ} {hm : m ≤ C.mT} (Δ : DomainSeq C.toScales m hm R) :
    ∃ (F : GField G C.size) (s u : Site C.size → G.carrier),
      F.toConfig = D.gaugeField ∧
      (∀ y, (s y : GLN) = D.centreGauge (5 * C.L ^ A.boundary.eMc * C.L ^ d.P.oldOrder n)
        (fun z ↦ (h₀ z : GLN)) y) ∧
      u = Δ.axialGaugeAt (TransportRule.mean C.toScales A.boundary.hr A.boundary.hG)
        A.boundary.hr s F ∧
      Δ.IsAxialGauge (TransportRule.mean C.toScales A.boundary.hr A.boundary.hG)
        A.boundary.hr (F.gauge u) ∧
      ∀ p ∈ Q, ∀ {f : d.Fields} {Y X : Finset (Site C.size)} {q : PairOn N Y}
        {U : SupportField G Y} {B : Form1 N C.size} {W₂ W₁ : Config N C.size},
        f.IsThird W₁ (k p) (D.withThird (c p) (k p) (w p)) →
        f.IsOver q U B W₂ W₁ (k p) → EqOnBondsIn d.regions.first (c p) f.c₁ →
        X ⊆ d.readSites →
        ∃ W, f.IsOver q U B W₂ W (k p) ∧
          (PairOn.ofCurrent (C.spacing 0) A.boundary.hG X
            ((D.withThird (c p) (k p) (w p)).config.gauge fun x ↦ u x),
            restrict X (F.gauge u)) ∈ f.readings W₂ W (k p) X := by
  obtain ⟨p, hp⟩ := hq
  obtain ⟨cr, W₁, H₁, H₂, y₁, S₀, T₁, A₁, H, gauges⟩ := hf.exists_isThirdPairOperation p hp
  obtain ⟨v, w', h', op, -⟩ := gauges
  obtain ⟨F, s, hF, hs⟩ := op.exists_gaugeField_and_centreGauge
    (5 * C.L ^ A.boundary.eMc * C.L ^ d.P.oldOrder n) h₀
  refine ⟨F, s, _, hF, hs, rfl, DomainSeq.isAxialGauge_gauge_axialGaugeAt _ _, ?_⟩
  intro z _ f Y X q U B W₂ W₁ h ho hc hx
  exact h.gauge_reading ho (fun b hb _ ↦ hc b hb) hF hx _

end CoreLean.WilsonLoop
