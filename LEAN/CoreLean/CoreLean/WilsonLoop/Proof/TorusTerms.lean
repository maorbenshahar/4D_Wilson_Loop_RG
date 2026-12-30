module

public import CoreLean.WilsonLoop.Core.TorusCollectedSum
public import CoreLean.WilsonLoop.Proof.TorusEmbedding

/-!
# Local terms on a cover

`StepFrame.FamiliesAgree.exists_lift_terms` compares both regular families and the 𝐑-family
on one lift of a connected domain ([WL] `lem:action-two-tori`, Core `def:grid-maps`(i)).

The 𝐑-term reads pairs on the enlarged domain. We lift that support first and restrict the
same shift for the two regular terms. `SameSystem.sameScales` supplies the grid conditions
for two step worlds. Identification of the families made by a run is separate.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RetainedVariational Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {m : ℕ} {hm : C.mT ≤ m} {Φ : StepFrame C G}
  {Φ' : StepFrame (C.onTorus m hm) G} {n : ℕ}
  {R : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}
  {R' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m hm).pi j hj)}
  {D : DensityCouplings N C} {D' : DensityCouplings N (C.onTorus m hm)}

/-- **The regular and 𝐑-terms on a lift** ([WL] `lem:action-two-tori`, family level).
For agreeing families, every connected domain whose 𝐑-support lies in an embedding object's
dependence set has a common lift with equal values at corresponding admissible arguments.
The domains of definition of the 𝐑-terms correspond as well. -/
theorem StepFrame.FamiliesAgree.exists_lift_terms
    (h : StepFrame.FamiliesAgree (C := C) (h := le_rfl) (h' := hm) Φ Φ' n R R' D D')
    {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j) (hjn : j ≤ n)
    (hs : SameScales Φ.D₀.toSeqDom Φ'.D₀.toSeqDom (j - 1))
    {k : ℕ} (hk : k ≤ C.mT + C.k) {S : Finset (Site C.size)} (he : C.Embeds k S)
    {X : Finset (C.pi j hj).Idx} (hX : IsConn X)
    (hY : (R j hj).sites X ⊆ C.dependenceSet k S) :
    ∃ (τ : LocalShift C.size (C.onTorus m hm).size (C.r j hj).side ((R j hj).sites X))
      (X' : Finset ((C.onTorus m hm).pi j hj).Idx), IsConn X' ∧
      (∀ x, criticalRegularPeriodReduction (CubeSystem.size_dvd_size_onTorus hm) (τ.map x) = x) ∧
      ((C.pi j hj).unionSites X).image τ.map = ((C.onTorus m hm).pi j hj).unionSites X' ∧
      (∀ q ∈ Φ.Sp.regularPairs Φ.c j hj X, ∀ q' ∈ Φ'.Sp.regularPairs Φ'.c j hj X',
        τ.Corr q q' → ∀ z z', (C.cells j hj).centre z ∈ (C.pi j hj).unionSites X →
          ((C.onTorus m hm).cells j hj).centre z' = τ.map ((C.cells j hj).centre z) →
          D'.E j hj X' q' z' = D.E j hj X q z) ∧
      (∀ q ∈ overPairs (torusOver Φ.D₀ hj (Φ.openOver R j)) X,
        ∀ q' ∈ overPairs (torusOver Φ'.D₀ hj (Φ'.openOver R' j)) X',
        τ.Corr q q' → ∀ z z', (C.cells j hj).centre z ∈ (C.pi j hj).unionSites X →
          ((C.onTorus m hm).cells j hj).centre z' = τ.map ((C.cells j hj).centre z) →
          D'.Ec j hj X' q' z' = D.Ec j hj X q z) ∧
      ∀ q q', τ.Corr q q' →
        (q ∈ (R j hj).domain X ↔ q' ∈ (R' j hj).domain X') ∧
        (q ∈ (R j hj).domain X → R' j hj X' q' = R j hj X q) := by
  obtain ⟨τ, hτ, -⟩ := he.exists_localShift_onTorus hk hY hm (C.r j hj).side
  have hsub : ((C.pi j hj).unionSites X : Set (Site C.size)) ⊆ (R j hj).sites X :=
    Finset.coe_subset.2 (CubeGrid.unionSites_mono (subset_enlargeIter _ _))
  have hd : C.L ^ (C.eM + (j - 1) + 1) ∣ (C.r j hj).side := by
    cases j with
    | zero => omega
    | succ i => exact pow_dvd_r_side hj
  obtain ⟨X', hX', e⟩ := τ.exists_isConn_image (C₁ := C) (C₂ := C.onTorus m hm)
    (D₁ := Φ.D₀) (D₂ := Φ'.D₀) (j := j) (by omega) hs hd hj hj hX hsub
  have h₁ := mem_domains.2 hX
  have h₂ := mem_domains.2 hX'
  exact ⟨τ, X', hX', hτ, e,
    h.regular j hj hj₁ hjn X h₁ X' h₂ (τ.restrict hsub dvd_rfl) e,
    h.regularC j hj hj₁ hjn X h₁ X' h₂ (τ.restrict hsub dvd_rfl) e,
    (h.rTerm j hj hj₁ hjn).agree X h₁ X' h₂ τ e⟩

end CoreLean.WilsonLoop
