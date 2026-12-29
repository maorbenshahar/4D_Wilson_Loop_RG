module

public import CoreLean.WilsonLoop.Core.ComponentReadingsActual
public import CoreLean.WilsonLoop.Proof.LowerScaleReading

/-!
# Lower-scale readings in a union of cubes

## Main definitions

* `Label.lowerCubeTerms` lists exactly the indices summed in Core `eq:lower-scale-chain`.
* `Label.LowerCubeBound` estimates a sublist at one argument per index.

## Main statements

`exists_lowerCubeBound_of_pairs` chooses the constant before the system, the label and
the list. `Label.LowerCubeBound.sum_le` sums the estimate over a union of cubes.

## Implementation notes

The selector may depend on the term, as in (K3) of `def:left-behind`. Only selected
arguments have to belong to the reading sets. Far terms and remainders are separate
in the proof of `lem:component-cost`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open CubeGrid RetainedSmallField

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Pe : Type*}

namespace Label

open Classical in
/-- The three kinds of indices in a cube in Core `eq:lower-scale-chain`. -/
def lowerCubeTerms (ℓ : Label C n) (Δ : (C.pi n ℓ.ord_le).Idx) : Finset (TermIndex C) :=
  (univ.filter fun j : Fin n ↦ 1 ≤ (j : ℕ)).biUnion fun j ↦
    ((C.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).sites Δ)).image
      (.cell j (j.isLt.le.trans ℓ.ord_le)) ∪
    ((C.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((C.pi n ℓ.ord_le).sites Δ)).biUnion fun z ↦
      insert (.coupling j (j.isLt.le.trans ℓ.ord_le) z)
        (if (C.cells j (j.isLt.le.trans ℓ.ord_le)).centre z ∈
            ℓ.innerΛ j (j.isLt.le.trans ℓ.ord_le) then
          (ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z).image
            (.second j (j.isLt.le.trans ℓ.ord_le) z) else ∅)

/-- The sum of the layer counts in `eq:lower-scale-chain`, including the last layer. -/
def lowerScaleCount (ℓ : Label C n) (Ω : Finset (Site C.size)) : ℝ :=
  ∑ i : Fin (n + 1), (ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω : ℝ)

variable {ℓ : Label C n} {B : Finset (C.pi n ℓ.ord_le).Idx} {I : Finset (TermIndex C)}
  {f : TermIndex C → ℂ} {low : ℝ}

/-- Cube by cube estimate of Core `prop:lower-scale-chain` on the selected readings. -/
def LowerCubeBound (ℓ : Label C n) (B : Finset (C.pi n ℓ.ord_le).Idx)
    (I : Finset (TermIndex C)) (f : TermIndex C → ℂ) (low : ℝ) : Prop :=
  open Classical in
  ∀ Δ ∈ B, ∑ k ∈ I ∩ ℓ.lowerCubeTerms Δ, ‖f k‖ ≤
    low * ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).sites Δ)

/-- Additivity of the layer count over disjoint cubes of `π_n`, Core `eq:layers`. -/
theorem sum_lowerScaleCount_sites (ℓ : Label C n) (B : Finset (C.pi n ℓ.ord_le).Idx) :
    ∑ Δ ∈ B, ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).sites Δ) =
      ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites B) := by
  unfold lowerScaleCount
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi := (Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le
  let g := C.pi n ℓ.ord_le
  let c := C.cells i hi
  have hm : ∀ z ∈ ℓ.toDomainSeq.layer i hi ∩ c.pointsIn (g.unionSites B),
      g.cubeOf (c.centre z) ∈ B :=
    fun _ hz ↦ mem_unionSites.1 (mem_pointsIn.1 (mem_inter.1 hz).2)
  unfold DomainSeq.layerCount
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine sum_congr rfl fun Δ hΔ ↦ congrArg Nat.cast (congrArg card ?_)
  ext z
  rw [mem_filter, mem_inter, mem_inter, mem_pointsIn, mem_pointsIn, mem_unionSites, mem_sites]
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.symm ▸ hΔ⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

open Classical in
/-- Sum `eq:lower-scale-chain` on any collection of cubes, as in `lem:component-cost`. -/
theorem LowerCubeBound.sum_le (h : ℓ.LowerCubeBound B I f low) :
    ∑ k ∈ I ∩ B.biUnion ℓ.lowerCubeTerms, ‖f k‖ ≤
      low * ℓ.lowerScaleCount ((C.pi n ℓ.ord_le).unionSites B) := by
  rw [← sum_lowerScaleCount_sites, mul_sum]
  refine le_trans (sum_le_sum_sum_of_forall_exists_mem
    (u := fun Δ ↦ I ∩ ℓ.lowerCubeTerms Δ) ?_ (fun _ _ _ _ ↦ norm_nonneg _)) (sum_le_sum h)
  intro k hk
  obtain ⟨hi, hu⟩ := mem_inter.1 hk
  obtain ⟨Δ, hΔ, hm⟩ := mem_biUnion.1 hu
  exact ⟨Δ, hΔ, mem_inter.2 ⟨hi, hm⟩⟩

open Classical in
private theorem sum_lowerCubeTerms_le (Δ : (C.pi n ℓ.ord_le).Idx) (w : TermIndex C → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    ∑ k ∈ ℓ.lowerCubeTerms Δ, w k ≤
      ∑ j ∈ univ.filter fun j : Fin n ↦ 1 ≤ (j : ℕ),
        (∑ Q ∈ (C.pi j (j.isLt.le.trans ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).sites Δ),
            w (.cell j (j.isLt.le.trans ℓ.ord_le) Q) +
          ∑ z ∈ (C.cells j (j.isLt.le.trans ℓ.ord_le)).pointsIn ((C.pi n ℓ.ord_le).sites Δ),
            ((∑ X ∈ ℓ.baseDomains (j.isLt.le.trans ℓ.ord_le) z,
              if (C.cells j (j.isLt.le.trans ℓ.ord_le)).centre z ∈
                  ℓ.innerΛ j (j.isLt.le.trans ℓ.ord_le) then
                w (.second j (j.isLt.le.trans ℓ.ord_le) z X) else 0) +
              w (.coupling j (j.isLt.le.trans ℓ.ord_le) z))) := by
  unfold lowerCubeTerms
  refine (sum_le_sum_sum_of_forall_exists_mem (fun _ h ↦ mem_biUnion.1 h)
    (fun _ _ k _ ↦ hw k)).trans (sum_le_sum fun j _ ↦ ?_)
  refine (Contracted.Grid.sum_union_le' _ _ hw).trans (add_le_add
    (sum_image_le_of_nonneg (fun _ _ ↦ hw _)) ?_)
  refine (sum_le_sum_sum_of_forall_exists_mem (fun _ h ↦ mem_biUnion.1 h)
    (fun _ _ k _ ↦ hw k)).trans (sum_le_sum fun z _ ↦ ?_)
  rw [← singleton_union, add_comm]
  refine (Contracted.Grid.sum_union_le' _ _ hw).trans (add_le_add (sum_singleton _ _).le ?_)
  split_ifs
  · exact sum_image_le_of_nonneg (fun _ _ ↦ hw _)
  · simp

end Label

variable {T : TermAction N C Pe} {D : DensityCouplings N C} {ℓ : Label C n}
  {α : ℂ} {hG : G.LieInput} {𝒜 : TermIndex C → Set (TermArgument N C.size Pe)}

open Classical in
/-- Boundedness for every index of the cube list in Core `eq:lower-scale-chain`. -/
theorem TermAction.IsLowerScaleBounded.bddAbove {Δ : (C.pi n ℓ.ord_le).Idx}
    (h : T.IsLowerScaleBounded D ℓ α hG 𝒜 Δ) {k : TermIndex C} (hk : k ∈ ℓ.lowerCubeTerms Δ) :
    BddAbove (Set.range fun A : 𝒜 k ↦ ‖T.termAt D ℓ α hG k A‖) := by
  obtain ⟨j, hj, hm⟩ := mem_biUnion.1 hk
  have hj₁ := (mem_filter.1 hj).2
  rcases mem_union.1 hm with hc | hu
  · obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hc
    exact h.cell j _ hj₁ j.isLt Q hQ
  obtain ⟨z, hz, hk⟩ := mem_biUnion.1 hu
  rcases mem_insert.1 hk with rfl | hk
  · exact h.coupling j _ hj₁ j.isLt z hz
  split at hk
  · rename_i hi
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hk
    exact h.second j _ hj₁ j.isLt z hz hi X hX
  · exact (notMem_empty _ hk).elim

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

open Classical in
/-- Core `prop:lower-scale-chain` for any sublist of the terms of a body.
The constants precede the coupling, the regions and the choice of arguments.
For a difference in (K1) use this once on each label. -/
theorem exists_lowerCubeBound_of_pairs (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) (K : DensityConstructionConstants)
    (hκ : polarisationKappa ≤ K.κ) {cg CJ cρ cδ Cβc : ℝ} (hcg : 0 < cg) (hJ : 0 ≤ CJ)
    (hcρ : 0 < cρ) (hcδ : 0 < cδ) (hCβc : 0 ≤ Cβc) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ β' ∈ Set.Ioc 0 βd, ∃ Clow : ℝ, 0 ≤ Clow ∧
      ∀ {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ},
      P.IsAdmissible a ĝ → a.cg = cg → P.L = L → P.eM = eM → ĝ P.k ≤ 1 →
      ∀ c : DensityConstants P.toCubeSystem G, c.minimiser.IsMinimalOrbit c.hr c.hG →
        c.IsConstructionConstants K ĝ →
      ∀ (Pp : PairSpaceParams N P.toCubeSystem G) derived families relicFamilies,
        Pp.HasNumbers P₀ βd Br mc → (∀ j hj X, PairOn.trivial ∈ derived j hj X) →
      ∀ {n : ℕ} (D : DensityCouplings N P.toCubeSystem),
        D.IsRegularUpTo c (DensitySpaces.core Pp ĝ derived families relicFamilies) n →
        (∀ j (hj : j + 1 ≤ P.k), j + 1 < n → c.IsCovariantFamily hj (D.E (j + 1) hj)) →
      ∀ {ℓr : ℝ}, 32 * (P.M : ℝ) * P.L ^ P.k ≤ ℓr → ℓr ≤ P.size →
        D.HasReferenceCoefficients c K.refCoeff ℓr n →
        (∀ j, 1 ≤ j → j < n → |D.βc j| ≤ Cβc * c.Ec j) →
      ∀ {Pe : Type*} (T : TermAction N P.toCubeSystem Pe) (ℓ : Label P.toCubeSystem n),
        ℓ.Separated → ℓ.AreCutoffs T.cutoff →
      ∀ (B : Finset (P.pi n ℓ.ord_le).Idx) (α : ℂ) (hG : G.LieInput)
        (𝒜 : TermIndex P.toCubeSystem → Set (TermArgument N P.size Pe))
        (R : EvaluationRadii) (𝓚 : ConstructionClasses P.toCubeSystem G),
        R.CJ = CJ →
        (∀ j, 1 ≤ j → j < n → cρ * ĝ j ≤ R.ρ₂ j) →
        (∀ j, 1 ≤ j → j < n → Real.sqrt N * R.ρ₀ j ≤ 1 / 2 * (P.L : ℝ)⁻¹ ^ 2) →
        (∀ i ≤ n, 3 ≤ i → R.ρ₁ i ≤ 1 / 512) →
        (DensitySpaces.core Pp ĝ derived families relicFamilies).ContainsLowerPairs ℓ Pp R 𝓚 →
      ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 512), (P.M : ℝ) * t ≤ cD →
        (∀ Δ ∈ B, T.LowerScalePairs ℓ hG 𝒜 Δ Pp
          (DensitySpaces.core Pp ĝ derived families relicFamilies) R 𝓚 c.ᾱ₀ c.ᾱ₁ t β' (min cδ 1)) →
        ∀ (I : Finset (TermIndex P.toCubeSystem))
          (A : TermIndex P.toCubeSystem → TermArgument N P.size Pe),
          (∀ k ∈ I, A k ∈ 𝒜 k) →
          ℓ.LowerCubeBound B I (fun k ↦ T.termAt D ℓ α hG k (A k)) Clow := by
  obtain ⟨cD, hcD, H⟩ := exists_lowerScaleChain_le_of_pairs hsimple hL hP₀ hβd Br mc eM K hκ
    hcg hJ hcρ hcδ hCβc
  refine ⟨cD, hcD, fun β' hβ' ↦ ?_⟩
  obtain ⟨Clow, hClow, h⟩ := H β' hβ'
  refine ⟨Clow, hClow, ?_⟩
  intro a P ĝ ha hcga hPL hPM hγ c hc hcK Pp derived families relicFamilies hPp htriv n D hD hcov
    ℓr hr hrT hDβ hβc Pe T ℓ hs hφ B α hG 𝒜 R 𝓚 hCJ hρ h₀ h₁ hP t ht hMt hread I A hA Δ hΔ
  obtain ⟨hb, hsum⟩ := h ha hcga hPL hPM hγ c hc hcK Pp derived families relicFamilies hPp htriv
    D hD hcov hr hrT hDβ hβc T ℓ hs hφ Δ α hG 𝒜 R 𝓚 hCJ hρ h₀ h₁ hP t ht hMt (hread Δ hΔ)
  have hnn (k) : 0 ≤ T.termSup D ℓ α hG 𝒜 k := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine le_trans ?_ ((Label.sum_lowerCubeTerms_le (ℓ := ℓ) Δ _ hnn).trans hsum)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (inter_subset_right (s₁ := I)) (fun k _ _ ↦ hnn k))
  exact sum_le_sum fun k hk ↦ TermAction.norm_termAt_le_termSup (hb.bddAbove (mem_inter.1 hk).2)
    (hA k (mem_inter.1 hk).1)

end CoreLean.WilsonLoop

end
