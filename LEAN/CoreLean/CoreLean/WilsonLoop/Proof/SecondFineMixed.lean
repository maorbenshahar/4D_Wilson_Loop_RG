module

public import CoreLean.WilsonLoop.Proof.SecondFine
public import CoreLean.WilsonLoop.Proof.SecondFineMove

/-!
# Both reads of a finer second-family term — Core `prop:lower-scale-chain`

## Main statements

`TermAction.second_fine_of_mixed` supplies `TermAction.LowerScaleReading.second_fine`
when each argument is either a smooth pair or the pair P of case (c). The choice,
the family and the individual constants may depend on the argument. Only the
upper bound `s` and the trivial-coordinate hypothesis are shared across reads.

## References

Core `prop:lower-scale-chain`, "The second family", `prop:finer-second-order`,
`lem:trivial-coordinates`, `def:evaluation-pairs` (E3)–(E4).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {j i n : ℕ}
  {hG : G.LieInput} {β t β' r d h s : ℝ} {Z : Finset (Site C.size)} {w : QWeights}

/-- The constant family of the identity realizes case (c) of `prop:lower-scale-chain`
for any nonnegative radii, even on a coordinate box which is not a cube. The
family on the domain comes from the origin of `lem:trivial-coordinates`(i). -/
theorem MovedSecondRead.trivial {X : Finset (Site C.size)}
    {𝒜 : Set (PolydiscFamily (PairOn N X))} {𝔓 : Set (PairOn N X)}
    (hXZ : X ⊆ Z) (ht : 0 ≤ t) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hc : IsTrivialCoordinateFamily hG C X Z j β w 𝒜 𝔓) :
    Nonempty (MovedSecondRead hG C hXZ j i β t β' r d 𝒜 𝔓 .trivial) := by
  have hi := C.spacing_pos i
  have hj := C.spacing_pos j
  have h₀ := C.spacing_pos 0
  have hcpt (P : Site C.size → Prop) :
      BaseComponent (1 : Config N C.size) P (C.spacing i) β d 0 := by
    constructor
    · intro x _
      simp only [Pi.zero_apply, norm_zero]
      positivity
    · intro x z _ _ _ _ γ _
      simp only [Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, norm_zero]
      positivity
  have hm : SecondMove (Q := univ) G 1 i β r d .trivial 0 0 :=
    { cfg := fun b ↦ by rw [expMul_zero_left]; rfl
      mem := fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie
      field := IsFieldOfSize.zero hr
      entry := SecondEntryForms.isFormOf_zero _ _ _ _
      size :=
        { K := fun _ _ ↦ hcpt _
          ψ := hcpt _
          p := fun _ _ ↦ by
            simp only [SecondEntryForms.zero_p, Pi.zero_apply, norm_zero]
            positivity } }
  let M : SecondMoveFamily hG C univ j i β t β' r d 1 :=
    { Ω := Set.univ
      isOpen := isOpen_univ
      convex := convex_univ
      conj := fun _ _ ↦ Set.mem_univ _
      U := 1
      real_base := fun _ _ ↦ G.carrier.one_mem
      u := 1
      A := 0
      F₀ := 0
      base := by rw [PairOn.ofCurrent_one]; exact IsSmoothPairRep.trivial G (by positivity) ht
      pair := fun _ ↦ .trivial
      B := fun _ ↦ 0
      F := fun _ ↦ 0
      move := fun _ _ ↦ hm }
  have he (y) : (M.pair y).finerPair C = (1, 0) := by
    simp only [M, PairOn.finerPair, PairOn.toConfig_trivial, Config.cast_one,
      PairOn.interiorPart_trivial, PairOn.toForm_trivial]
    congr 1
    funext μ x
    exact Form1.cast_apply _ _ μ x
  refine ⟨{ Y := univ
            contains := subset_univ _
            paths := fun _ _ _ _ _ _ _ ↦ mem_univ _
            dim := 1
            family := M
            point := 0
            mem := Set.mem_univ _
            mem_pairs := by
              simpa only [second_zero, PairOn.fromFinerPair_one_zero] using
                (hc 0 (by rw [map_zero]; exact one_pos)).mem.1
            agrees := PairOn.EqOnInterior.refl _
            analytic := ?_
            real_log := ?_
            real_pair := ?_
            along := ?_ }⟩
  · intro y _
    constructor <;> intros <;> simp only [SecondMoveFamily.coords, M] <;> exact analyticAt_const
  · intro y _ _ ν x
    suffices ∀ {k : ℕ} (e : C.size = k) (z : Site k) (F : SecondEntryForms N C.size),
        ((smoothQuint univ (movedForm (C.spacing 0) (AdF1 (fun x ↦ M.u x) (M.B y)) M.A)
          F).cast e).B ν z ∈ G.lie from this C.size_eq_N0 x _
    rintro _ rfl z F
    simpa [M, smoothQuint, movedForm_apply, AdF1, Ad, psi] using G.zero_mem_lie
  · intro y _ _
    rw [he]
    exact ⟨fun _ _ ↦ G.carrier.one_mem, fun _ _ ↦ G.zero_mem_lie⟩
  · intro y _
    obtain ⟨φ, hφ, ha, hD, v, _, hv, heq⟩ := hc 0 (by rw [map_zero]; exact one_pos)
    refine ⟨φ, hφ, ha, hD, fun _ ↦ v 0, analyticAt_const, hv, ?_⟩
    refine Filter.Eventually.of_forall fun z ↦ ?_
    simpa only [Function.comp_apply, he, second_zero] using heq.eq_of_nhds

/-- The alternatives in Core `prop:lower-scale-chain` for one argument of a finer
term. The smooth size or the size computed from (E3)–(E4) must be at most `s`. -/
def IsSecondFineRead (hG : G.LieInput) (C : CubeSystem) {X Z : Finset (Site C.size)}
    (hXZ : X ⊆ Z) (j i : ℕ) (β h s : ℝ) (𝒜 : Set (PolydiscFamily (PairOn N X)))
    (𝔓 : Set (PairOn N X)) (p : PairOn N X) : Prop :=
  (∃ t ∈ Set.Ioc (0 : ℝ) s, ∃ β', Nonempty (SmoothSecondRead C G hXZ j β h t β' 𝒜 𝔓 p)) ∨
  ∃ t ∈ Set.Icc (0 : ℝ) (1 / 32), ∃ r ≥ 0, (1 + 8 * t) * r ≤ 1 / 8 ∧
    ∃ d ≥ 0, secondMoveSize t r d ≤ s ∧
      ∃ β', Nonempty (MovedSecondRead hG C hXZ j i β t β' r d 𝒜 𝔓 p)

variable [NeZero N]

/-- **Core `prop:lower-scale-chain`, all three cases.** Use the common size
in both tests of `prop:finer-second-order` and in the final bound. -/
theorem RegularFamily.IsRegularAlong.norm_sub_le_of_second_read {π c : CubeGrid C.size}
    {E : RegularFamily N π c} {𝔒 : PairSetsOver N π} {E₀ κ CJ ρ : ℝ}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ) (hsimple : G.IsSimple)
    (hji : j < i) (hi : i ≤ C.k) (he : h = C.spacing j / C.spacing i)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hZ : π.unionSites X ⊆ Z)
    {δ : ℝ} {x₀ crd} (hg : BoxGeom C.seqDom (C.toTorus Z) j δ x₀ crd)
    (hw : w.Le N (finerWeight N C.L CJ ρ))
    (hc : IsTrivialCoordinateFamily hG C (π.unionSites X) Z j β w
      (overFamilies 𝔒 X) (overPairs 𝔒 X))
    (hsize : δ * (h * s) ≤ 1 / 2048)
    (hσ : finerWeight N C.L CJ ρ * δ * (3 * h ^ 2 * s + (h * s) ^ 2) ≤ 1 / 4)
    {p : PairOn N (π.unionSites X)}
    (R : IsSecondFineRead hG C hZ j i β h s (overFamilies 𝔒 X) (overPairs 𝔒 X) p) :
    ‖E X p z - E X .trivial z‖ ≤ 32 * (E₀ * Real.exp (-(κ * π.linSize X))) *
      (finerWeight N C.L CJ ρ * δ * 4 * h ^ 2 * s) ^ 2 := by
  have hϱ := (hE.trivTerm hX hz hZ hc).bound_nonneg
  have hΛ := hw.pos
  have hδ := zero_lt_one.trans_le hg.one_le
  have hh : 0 < h := he.symm ▸ div_pos (C.spacing_pos j) (C.spacing_pos i)
  rcases R with ⟨t, ht, β', ⟨M⟩⟩ | ⟨t, ht, r, hr, hr', d, hd, hle, β', ⟨M⟩⟩
  · have ht₀ := ht.1
    have hts := ht.2
    refine (hE.norm_sub_le_of_smooth hsimple hji hi he ⟨ht₀, hts.trans hs.2⟩ hβ
      hX hz hZ hg hw hc (le_trans ?_ hsize) (le_trans ?_ hσ) M).trans ?_ <;> gcongr
  · have hb := hE.norm_sub_le_of_move hsimple hji hi he ht hr hr' hd hβ hle hs.1
      hX hz hZ hg hw hc hsize hσ M
    have hs₀ := hs.1
    refine hb.trans (mul_le_mul (by linarith only [hϱ])
      (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _) (by positivity))
    rw [show finerWeight N C.L CJ ρ * δ * 4 * h ^ 2 * s =
      finerWeight N C.L CJ ρ * δ * (4 * h ^ 2 * s) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_of_le_one hs₀.le hs.2 (by norm_num : 2 ≠ 0))
      (sq_nonneg h)]

variable {P : Type*}

/-- The shared hypotheses at a domain of the second family in Core
`prop:lower-scale-chain`. The alternative is taken separately at each argument. -/
structure DensitySpaces.MixedSecondFineFamilies (S : DensitySpaces N C) (hG : G.LieInput)
    {j : ℕ} {hj : j ≤ C.k} {X : Finset (C.pi j hj).Idx}
    (hZ : (C.pi j hj).unionSites X ⊆ Z) (i : ℕ) (β h s Λ : ℝ)
    (args : Set (TermArgument N C.size P)) : Prop where
  /-- Coordinate membership and the weight comparison of `lem:trivial-coordinates`(i). -/
  coordinates : ∃ w : QWeights, w.Le N Λ ∧
    IsTrivialCoordinateFamily hG C ((C.pi j hj).unionSites X) Z j β w
      (S.families j hj X) (S.derived j hj X)
  /-- Each argument is read as in cases (a)–(b) or as the move P in case (c). -/
  reads : ∀ A ∈ args, IsSecondFineRead hG C hZ j i β h s
    (S.families j hj X) (S.derived j hj X) (A.pairOn _)

/-- **Core `prop:lower-scale-chain`, the second family including P.** This gives
`TermAction.LowerScaleReading.second_fine` with a common `s ≤ 1` at each domain.
The hypotheses on reads are needed only below the diameter cutoff. -/
theorem TermAction.second_fine_of_mixed [CompactSpace G.carrier] (hsimple : G.IsSimple)
    {D : DensityCouplings N C} {c : DensityConstants C G} {S : DensitySpaces N C}
    (hD : D.IsRegularUpTo c S n) (T : TermAction N C P) (ℓ : Label C n) (a : ℂ)
    (hG : G.LieInput) (𝒜 : TermIndex C → Set (TermArgument N C.size P))
    (Δ : (C.pi n ℓ.ord_le).Idx) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (CJ : ℝ) (ρ : ℕ → ℝ)
    {cδ : ℝ} (hcδ : cδ ≤ 1)
    (hread : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
      ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          ∃ s ∈ Set.Ioc (0 : ℝ) 1, C.finerDiameter X ≤ cδ * (C.L : ℝ) ^ (i - j) →
            S.MixedSecondFineFamilies hG
              (C.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)
              i β ((C.L : ℝ) ^ (i - j))⁻¹ s (finerWeight N C.L CJ (ρ j))
              (𝒜 (.second j hj z X))) :
    ∀ j (hj : j ≤ C.k), 1 ≤ j → j < n → ∀ i ≤ n, j + 2 ≤ i →
      ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          ∃ δ ∈ Set.Icc 0 (5 * 2 ^ 9 * C.L * C.M * (1 + (C.pi j hj).linSize X)),
          ∃ s ∈ Set.Icc (0 : ℝ) 1,
            δ * (((C.L : ℝ) ^ (i - j))⁻¹ * s) ≤ 1 / 2048 →
            finerWeight N C.L CJ (ρ j) * δ *
              (3 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * s + (((C.L : ℝ) ^ (i - j))⁻¹ * s) ^ 2) ≤
              1 / 4 →
            δ ≤ cδ * (C.L : ℝ) ^ (i - j) → ∀ A ∈ 𝒜 (.second j hj z X),
              ‖T.termAt D ℓ a hG (.second j hj z X) A‖ ≤
                32 * (c.Ec j * Real.exp (-(c.κ * (C.pi j hj).linSize X))) *
                  (finerWeight N C.L CJ (ρ j) * δ * 4 * ((C.L : ℝ) ^ (i - j))⁻¹ ^ 2 * s) ^ 2 := by
  intro j hj hj₁ hjn i hi hji z hz hzΛ X hX
  obtain ⟨s, hs, hF⟩ := hread j hj hj₁ hjn i hi hji z hz hzΛ X hX
  refine ⟨C.finerDiameter X, ⟨zero_le_one.trans (C.one_le_finerDiameter X), le_rfl⟩,
    s, ⟨hs.1.le, hs.2⟩, fun hsize hσ hδ A hA ↦ ?_⟩
  have hfit := hδ.trans (mul_le_of_le_one_left (by positivity) hcδ)
  obtain ⟨hXd, hzX, -⟩ := mem_filter.1 hX
  have hjlt : j < i := by omega
  have hik := hi.trans ℓ.ord_le
  obtain ⟨x₀, crd, hg⟩ := C.exists_boxGeom_trivialBox hjlt hik (Cubes.mem_domains.1 hXd) hfit
  obtain ⟨w, hw, hc⟩ := (hF hδ).coordinates
  have R := (hF hδ).reads A hA
  rw [termAt, PairOn.ofCurrent_one]
  exact (hD.regularC j hj hj₁ hjn.le).norm_sub_le_of_second_read hsimple hjlt hik
    (C.spacing_div_spacing_eq_inv_pow hjlt.le).symm hs hβ hXd hzX
    (C.unionSites_subset_trivialBox (le_trans hjlt hik) X) hg hw hc hsize hσ R

end CoreLean.WilsonLoop

end
