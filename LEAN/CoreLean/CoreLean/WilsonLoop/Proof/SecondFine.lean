module

public import CoreLean.WilsonLoop.Core.SecondFamilyBox
public import CoreLean.WilsonLoop.Core.SecondFamilyTerm
public import CoreLean.WilsonLoop.Proof.LowerScaleChain

/-!
# The second family at smooth pairs — Core `prop:lower-scale-chain`

## Main definitions

`SmoothSecondRead` exhibits a pair read by the chain on a holomorphic family of
smooth pairs. `DensitySpaces.SecondFineFamilies` collects the family hypotheses
for a domain and its base point, uniformly over the arguments read.

## Main statements

`TermAction.second_fine_of_smooth` supplies the `second_fine` field of
`TermAction.LowerScaleReading` for these reads with any cutoff `0 < c_□ ≤ 1`.

## Implementation notes

The term is evaluated on the restriction to its domain, with the value at the
trivial pair subtracted. The family hypotheses concern pairs only. The separate
bounds at the pair `P` in case (c) are not treated here.

## References

Core `prop:lower-scale-chain` ("The second family"), `prop:finer-second-order`,
`def:derived-terms`, `lem:finer-sum`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {j i n : ℕ} {β h t β' : ℝ}

/-- **Core `prop:lower-scale-chain`, cases (a) and (b).** A pair on `X` read on a
smooth family on `Y ⊇ Z`. The pair need agree with the restriction only on the
configuration and the interior second entry. The fixed gauge belongs to the
smooth family. -/
structure SmoothSecondRead (C : CubeSystem) (G : GaugeGroup N) {X Z : Finset (Site C.size)}
    (hXZ : X ⊆ Z) (j : ℕ) (β h t β' : ℝ) (𝒜 : Set (PolydiscFamily (PairOn N X)))
    (𝔓 : Set (PairOn N X)) (p : PairOn N X) where
  /-- The cube on which the chain pair is smooth in cases (a) and (b). -/
  Y : Finset (Site C.size)
  /-- The coordinate box of `def:trivial-coordinates` lies in the smooth region. -/
  contains : Z ⊆ Y
  /-- Number of complex parameters of the argument and the chain polydiscs. -/
  dim : ℕ
  /-- The representatives in one fixed real gauge satisfying `def:smooth-pair`. -/
  family : SmoothTermFamily C G Y j β h t β' (Fin dim)
  /-- Parameter of the pair at which the second-family term is read. -/
  point : Fin dim → ℂ
  /-- The read lies in the parameter domain of `prop:finer-second-order`. -/
  mem : point ∈ family.Ω
  /-- The argument is a pair of `𝔓_j(X)`, at which `def:derived-terms`(i) gives the value. -/
  mem_pairs : p ∈ 𝔓
  /-- Restriction to the bonds and interior second entries used by `def:derived-terms`(i). -/
  agrees : ((family.pair point).restrict (hXZ.trans contains)).EqOnInterior p
  /-- Holomorphy of the five coordinates in `prop:finer-second-order`. -/
  analytic : ∀ s ∈ family.Ω, AnQuint family.coords s
  /-- The small logarithm in the fixed gauge is real at real parameters. -/
  real_log : ∀ s ∈ family.Ω, star s = s → ∀ ν x, (family.coords s).B ν x ∈ G.lie
  /-- The configuration and second entry are real on the real slice. -/
  real_pair : ∀ s ∈ family.Ω, star s = s → IsRealPair G ((family.pair s).finerPair C)
  /-- Local membership in the families of `def:derived-terms`(i) throughout the domain. -/
  along : ∀ s ∈ family.Ω, PairOn.InFamilyAt G 𝒜 𝔓
    (fun r ↦ PairOn.fromFinerPair C X ((family.pair r).finerPair C)) s

variable {hG : G.LieInput} {w : QWeights} {Z : Finset (Site C.size)}

/-- The identity read is realised by the constant smooth family for any nonnegative
bounds, using the origin of Core `lem:trivial-coordinates`(i) for family membership. -/
theorem SmoothSecondRead.trivial {X : Finset (Site C.size)}
    {𝒜 : Set (PolydiscFamily (PairOn N X))} {𝔓 : Set (PairOn N X)}
    (hXZ : X ⊆ Z) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hc : IsTrivialCoordinateFamily hG C X Z j β w 𝒜 𝔓) :
    Nonempty (SmoothSecondRead C G hXZ j β h t β' 𝒜 𝔓 .trivial) := by
  let M : SmoothTermFamily C G Z j β h t β' (Fin 1) :=
    { Ω := Set.univ
      isOpen := isOpen_univ
      convex := convex_univ
      conj := fun _ _ ↦ Set.mem_univ _
      u := 1
      pair := fun _ ↦ .trivial
      A := fun _ ↦ 0
      F := fun _ ↦ 0
      rep := fun _ _ ↦ IsSmoothPairRep.trivial G hh ht }
  have he (s) : (M.pair s).finerPair C = (1, 0) := by
    simp only [M, PairOn.finerPair, PairOn.toConfig_trivial, Config.cast_one,
      PairOn.interiorPart_trivial, PairOn.toForm_trivial]
    congr 1
    funext μ x
    exact Form1.cast_apply _ _ μ x
  refine ⟨{ Y := Z
            contains := Subset.rfl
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
  · intro s _
    constructor <;> intros <;> simp only [SmoothTermFamily.coords, M] <;> exact analyticAt_const
  · intro s _ _ ν x
    suffices ∀ {m : ℕ} (e : C.size = m) (y : Site m),
        ((smoothQuint Z (M.A s) (M.F s)).cast e).B ν y ∈ G.lie from this C.size_eq_N0 x
    rintro _ rfl y
    simp only [Quint.cast_rfl, M, smoothQuint, Pi.zero_apply, ite_self]
    exact G.zero_mem_lie
  · intro s _ _
    rw [he]
    exact ⟨fun _ _ ↦ G.carrier.one_mem, fun _ _ ↦ G.zero_mem_lie⟩
  · intro s _
    obtain ⟨φ, hφ, ha, hD, v, _, hv, heq⟩ := hc 0 (by rw [map_zero]; exact one_pos)
    refine ⟨φ, hφ, ha, hD, fun _ ↦ v 0, analyticAt_const, hv, ?_⟩
    refine Filter.Eventually.of_forall fun r ↦ ?_
    simpa only [Function.comp_apply, he, second_zero] using heq.eq_of_nhds

variable [NeZero N]

/-- **Core `prop:finer-second-order` applied to a smooth read.** Clause (i) of
`def:derived-terms` identifies the actual argument with the interior representative
and gives holomorphy along the family. -/
theorem RegularFamily.IsRegularAlong.norm_sub_le_of_smooth {π c : CubeGrid C.size}
    {E : RegularFamily N π c} {𝔒 : PairSetsOver N π} {E₀ κ CJ ρ : ℝ}
    (hE : E.IsRegularAlong G 𝔒 E₀ κ) (hsimple : G.IsSimple)
    (hji : j < i) (hi : i ≤ C.k) (he : h = C.spacing j / C.spacing i)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num)
    {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hZ : π.unionSites X ⊆ Z)
    {δ : ℝ} {x₀ crd} (hg : BoxGeom C.seqDom (C.toTorus Z) j δ x₀ crd)
    (hw : w.Le N (finerWeight N C.L CJ ρ))
    (hc : IsTrivialCoordinateFamily hG C (π.unionSites X) Z j β w
      (overFamilies 𝔒 X) (overPairs 𝔒 X))
    (hs : δ * (h * t) ≤ 1 / 2048)
    (hσ : finerWeight N C.L CJ ρ * δ * (3 * h ^ 2 * t + (h * t) ^ 2) ≤ 1 / 4)
    {p : PairOn N (π.unionSites X)}
    (R : SmoothSecondRead C G hZ j β h t β' (overFamilies 𝔒 X) (overPairs 𝔒 X) p) :
    ‖E X p z - E X .trivial z‖ ≤ 32 * (E₀ * Real.exp (-(κ * π.linSize X))) *
      (finerWeight N C.L CJ ρ * δ * 4 * h ^ 2 * t) ^ 2 := by
  have hf := hE.trivTerm hX hz hZ hc
  have hb := hf.finer_smooth_pair hsimple hji hi he ht hβ.1 hβ.2 R.contains hg hw hs hσ
    R.family R.analytic (fun s h₁ h₂ ν ↦ R.real_log s h₁ h₂ ν x₀)
    (fun s h₁ ↦ (R.along s h₁).analyticAt (hE.along hX hz))
    (fun s h₁ h₂ ↦ ⟨(R.along s h₁).mem.1, R.real_pair s h₁ h₂⟩) R.mem
  have hm := (R.along _ R.mem).mem.1
  have hXY := hZ.trans R.contains
  have heq := hE.interior_local X hX z hz _ hm p R.mem_pairs (by
    rw [PairOn.fromFinerPair_finerPair hXY]
    exact (PairOn.eqOnInterior_interiorPart _).symm.trans R.agrees)
  rw [← heq]
  simpa only [PairOn.fromFinerPair_one_zero] using hb

variable {P : Type*}

/-- The two kinds of families needed at one finer term in Core `prop:lower-scale-chain`.
The weights are those of `eq:trivial-coordinates-norm` or any weights satisfying
the same comparison and family inclusion. The bound `t` is common to all reads. -/
structure DensitySpaces.SecondFineFamilies (S : DensitySpaces N C) (hG : G.LieInput)
    {j : ℕ} {hj : j ≤ C.k} {X : Finset (C.pi j hj).Idx}
    (hZ : (C.pi j hj).unionSites X ⊆ Z) (β h t β' Λ : ℝ)
    (args : Set (TermArgument N C.size P)) : Prop where
  /-- The family of `lem:trivial-coordinates`(i) with the weight bound of
  `prop:finer-second-order`. -/
  coordinates : ∃ w : QWeights, w.Le N Λ ∧
    IsTrivialCoordinateFamily hG C ((C.pi j hj).unionSites X) Z j β w
      (S.families j hj X) (S.derived j hj X)
  /-- Every argument is a restriction of a smooth family in cases (a) and (b) of
  `prop:lower-scale-chain`. -/
  reads : ∀ A ∈ args, Nonempty (SmoothSecondRead C G hZ j β h t β'
    (S.families j hj X) (S.derived j hj X) (A.pairOn _))

/-- **Core `prop:lower-scale-chain`, the second family at smooth pairs.** The field
`TermAction.LowerScaleReading.second_fine` with `c_□ ≤ 1`, `Λ j = C_F L⁶ C_J / ρ₂,j`
and the constants of the density. For the domains passing the diameter cutoff
the input specifies the families of the pairs, independently of the term values.
The two remaining smallness tests are those of `prop:finer-second-order`. -/
theorem TermAction.second_fine_of_smooth [CompactSpace G.carrier] (hsimple : G.IsSimple)
    {D : DensityCouplings N C} {c : DensityConstants C G} {S : DensitySpaces N C}
    (hD : D.IsRegularUpTo c S n) (T : TermAction N C P) (ℓ : Label C n) (a : ℂ)
    (hG : G.LieInput) (𝒜 : TermIndex C → Set (TermArgument N C.size P))
    (Δ : (C.pi n ℓ.ord_le).Idx) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (β' CJ : ℝ) (ρ : ℕ → ℝ)
    {cδ : ℝ} (hcδ : cδ ≤ 1)
    (hread : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
      ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          ∃ s ∈ Set.Ioc (0 : ℝ) 1, C.finerDiameter X ≤ cδ * (C.L : ℝ) ^ (i - j) →
            S.SecondFineFamilies hG
              (C.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)
              β ((C.L : ℝ) ^ (i - j))⁻¹ s β' (finerWeight N C.L CJ (ρ j))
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
  obtain ⟨R⟩ := (hF hδ).reads A hA
  rw [termAt, PairOn.ofCurrent_one]
  exact (hD.regularC j hj hj₁ hjn.le).norm_sub_le_of_smooth hsimple hjlt hik
    (C.spacing_div_spacing_eq_inv_pow hjlt.le).symm hs hβ hXd hzX
    (C.unionSites_subset_trivialBox (le_trans hjlt hik) X) hg hw hc hsize hσ R

end CoreLean.WilsonLoop

end
