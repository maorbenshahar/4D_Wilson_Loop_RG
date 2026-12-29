module

public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Proof.LowerBoxGauges
public import CoreLean.WilsonLoop.Proof.LowerRootRegular

/-!
# The gauges (E2) at the minimiser roots, from the gauges of the boxes

The condition (E2) of `def:evaluation-pairs` asks for a small gauge on `□ ∩ X` for the cubes `□` of
side `10 M a_m` to `20 M a_m` of the classes of the indices `m ≤ j`.  Where a field is regular in
the unit `a_m` on a margin of the cubes of the class `m` which meet `X`, the gauge is that of the
box `□` (`exists_hasGaugeOn_box`), with a bound which is linear in the constant of the regularity.
So a radius of the order of `ρ_{0,m}` is reached as soon as the plaquettes of the field are small
against `ρ_{0,m}`.

At a minimiser root this holds on every part `X` of the set of the root in the support of the label:
by `def:evaluation-pairs`(i) the domains of the root contain the points of the domains of the label
within `20 M a_j` of `X`, and its support contains the margins `M a₁` of its first domain and of
`X`.  The block size of the root has to be at least that of the gauges of the boxes.

**What is not proved here.**  The result is that regularity layer by layer on a margin gives the
gauges of (E2) at the minimiser roots, with a constant which depends on `G` and `L` only.  It is
derived for `prop:lower-scale-chain`, and it does *not* prove Core `lem:layer-gauge-condition`: that
lemma is for a general critical configuration, with the constant `2L²B₃` and a bound of the current.
Its statements with its own conditions on the numbers (`MinimiserConstants.LayerGaugeCondition`,
`OperationPairs.LayerGaugeCondition`) are neither used nor discharged here.

## Main statements

* `HasLayerGauges.gauge`, `HasLayerGauges.congr`: the condition (E2) of a gauge transform, and of a
  configuration with the same values on the bonds of the set.
* `exists_hasLayerGauges_of_isRegularOn`: the condition (E2) of a field which is regular on the
  margins of the cubes, for any sequence `Ω`.
* `MinimiserRoot.IsAdmissible.isRegularOn_class`: the base of a root on these margins.
* `exists_hasLayerGauges_minimiserRoot`: the condition (E2) at a minimiser root.

## References

Core `def:evaluation-pairs`(E2), `prop:lower-scale-chain` ("The second family"),
`lem:sets-in-spaces`, `lem:layer-gauges`, `lem:layer-base`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks Finset SupportField

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section LayerGauges

variable {C : CubeSystem} {Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
  {X : Finset (Site C.size)} {r : ℕ → ℝ} {V V' : Config N C.size}

omit [NeZero N] in
/-- **The gauges of the cubes of a gauge transform** (Core `def:evaluation-pairs`(E2),
`def:pair-space-layers`): they are those of the configuration (`HasGaugeOn.gauge`). -/
theorem HasLayerGauges.gauge (h : HasLayerGauges C G Br Ω j X r V) (u : Site C.size → G.carrier) :
    HasLayerGauges C G Br Ω j X r (V.gauge fun x ↦ u x) where
  box_class m hm B hB := (h.box_class m hm B hB).gauge fun _ _ ↦ (u _).2
  box_top B hB hΩ := (h.box_top B hB hΩ).gauge fun _ _ ↦ (u _).2

omit [NeZero N] in
/-- The gauges of the cubes read the configuration on the bonds of `X` only (Core
`def:evaluation-pairs`(E2)). -/
theorem HasLayerGauges.congr (h : HasLayerGauges C G Br Ω j X r V) (hV : EqOnBondsIn X V V') :
    HasLayerGauges C G Br Ω j X r V' where
  box_class m hm B hB := (h.box_class m hm B hB).congr_of_subset hV fun _ hz ↦ hz.2
  box_top B hB hΩ := (h.box_top B hB hΩ).congr_of_subset hV fun _ hz ↦ hz.2

end LayerGauges

omit [NeZero N] in
/-- A field which is regular on a set is regular on its subsets (Core
`eq:sets-in-spaces-regular`). -/
theorem GField.IsRegularOn.mono {S : Scales} {hG : G.LieInput} {j : ℕ} {Y Y' : Finset (Site S.size)}
    {t : ℝ} {U : GField G S.size} (h : U.IsRegularOn S hG j Y t) (hY : Y' ⊆ Y) :
    U.IsRegularOn S hG j Y' t :=
  ⟨fun p hp ↦ h.plaqDev_le p (plaquettesIn_mono hY hp),
    fun b hb ↦ h.current_le b (innerBondsIn_mono hY hb)⟩

variable [CompactSpace G.carrier]

/-- **The condition (E2) of a regular field** (Core `def:evaluation-pairs`(E2), with
`lem:sets-in-spaces`, part (a) of the proof): there are `m₀`, `c > 0` and `B ≥ 0`, which depend on
`G` and `L` only, with the following property.  Let `M = L^{e_M}`, `e_M ≥ m₀`, and for every index
`m ≤ j` let `U` be regular in the unit `a_m` with the constant `t_m`, `M t_m ≤ c`, at the sites
within the distance `M a_{m-1}` of the points of `Ω_m` within `20 M a_m` of `X`.  Then `U` has the
gauges of (E2) on `X` for all radii `r_m` with `B t_m ≤ B_r r_m`. -/
theorem exists_hasLayerGauges_of_isRegularOn [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧ ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM →
      ∀ {j : ℕ}, j ≤ C.k → ∀ {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)}
        {U : GField G C.size} {t r : ℕ → ℝ} {Br : ℝ},
      (∀ m ≤ j, 0 ≤ t m) → (∀ m ≤ j, C.M * t m ≤ c) → (∀ m ≤ j, B * t m ≤ Br * r m) →
      (∀ m ≤ j, U.IsRegularOn C.toScales hG m
        (siteNbhd (Ω m ∩ siteNbhd X (20 * C.M * C.L ^ m)) (C.M * C.L ^ (m - 1))) (t m)) →
        HasLayerGauges C G Br Ω j X r U.toConfig := by
  obtain ⟨m₀, c, B, hc, hB, H⟩ := exists_hasGaugeOn_box (G := G) hG hL
  refine ⟨m₀, c, B, hc, hB, ?_⟩
  intro C hCL hCe j hj Ω X U t r Br ht hct hr hU
  -- the gauge of one cube of the index `m ≤ j`
  have key (m : ℕ) (hm : m ≤ j) (Q : CoverBox) (hQ : Q.IsSizedCube (C.L ^ (C.eM + m)))
      (hΩ : ∀ z ∈ Q.sites, ofs 0 z ∈ Ω m) :
      HasGaugeOn G (C.spacing 0) U.toConfig {z | z ∈ Q.sites ∧ ofs 0 z ∈ X}
        (C.spacing m) (Q.side * C.spacing 0 / C.spacing m * Br * r m) := by
    obtain ⟨-, hcubes, -, hside⟩ := hQ
    have hσ : 20 * C.L ^ (C.eM + m) = 20 * C.M * C.L ^ m := by
      rw [pow_add, CubeSystem.M, mul_assoc]
    by_cases hX : ∃ w ∈ Q.sites, ofs 0 w ∈ X
    swap
    · push Not at hX
      refine HasGaugeOn.of_empty (fun z hz ↦ ?_) _ _ _
      exact hX z hz.1 hz.2
    obtain ⟨w, hw, hwX⟩ := hX
    have hnear : ∀ z ∈ Q.sites, ofs 0 z ∈ Ω m ∩ siteNbhd X (20 * C.M * C.L ^ m) := fun z hz ↦ by
      refine mem_inter.2 ⟨hΩ z hz, mem_siteNbhd.2 ⟨_, hwX, dinf_ofs_le fun ν ↦ ?_⟩⟩
      have h₁ := hz ν
      have h₂ := hw ν
      have h₃ : (Q.len ν : ℤ) ≤ (20 * C.M * C.L ^ m : ℕ) := by
        exact_mod_cast (Q.len_le_side ν).trans (hside.trans_eq hσ)
      rw [abs_le]
      constructor <;> linarith
    have hq : 0 ≤ Q.side * C.spacing 0 / C.spacing m := by
      have := C.spacing_pos 0
      have := C.spacing_pos m
      positivity
    refine ((H hCL hCe (hm.trans hj) (ht m hm) (hct m hm) (hU m hm) Q hcubes ?_ hnear).mono_const
      ?_).mono fun z hz ↦ hz.1
    · refine (hside.trans_eq hσ).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ C.L_pos))
    · rw [mul_assoc _ Br]
      exact mul_le_mul_of_nonneg_left (hr m hm) hq
  exact ⟨fun m hm Q hQ ↦ key m hm.le Q hQ.1 fun z hz ↦ (mem_sdiff.1 (hQ.2.1 z hz)).1,
    fun Q hQ hΩ ↦ key j le_rfl Q hQ hΩ⟩

section Root

variable {C : CubeSystem} {A : ConstructionNumbers C G} {R : ℕ} [NeZero R] {d : MinimiserRoot A R}
  {n m l : ℕ} {ℓ : Label C n} {X Y : Finset (Site C.size)}

/-- **The base of a minimiser root on the margins of the cubes of (E2)** (Core
`def:evaluation-pairs`(i), `lem:layer-base`(i)): for a nontrivial base, a part `X` of the set of the
root in the support of the label and an index `l ≤ m`, the base is regular in the unit `a_l` at the
sites within the distance `M a_{l-1}` of the points of `Ω_l` within `20 M a_l` of `X`, with a
constant in proportion to its plaquette number `α_l`. -/
theorem MinimiserRoot.IsAdmissible.isRegularOn_class (h : d.IsAdmissible ℓ m Y)
    (hK : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hU : SupportField.restrict d.W.sites d.U ≠ 1) (hL : 21 ≤ C.L) (hlm : l ≤ m)
    (hl : l ≤ C.k) (hXY : X ⊆ Y) (hX : X ⊆ ℓ.support) {a : ℝ} (ha : 0 ≤ a)
    (hαa : d.α l ≤ a) (hc : (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L)
    (hs : 2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc) :
    d.U.IsRegularOn C.toScales A.boundary.hG l
      (siteNbhd (ℓ.Ω l ∩ siteNbhd X (20 * C.M * C.L ^ l)) (C.M * C.L ^ (l - 1)))
      (C.L ^ 3 * (2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a)) := by
  have hXs : X ⊆ Y ∩ ℓ.support := subset_inter hXY hX
  have hdom {i : ℕ} (hi : i ≤ m) :
      ℓ.Ω i ∩ siteNbhd X (20 * C.M * C.L ^ i) ⊆ d.D.Ω i :=
    (inter_subset_inter_left (siteNbhd_mono hXs (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right C.L_pos hi)))).trans (h.domains hU i hi)
  have hblock : C.M * C.L ^ (l - 1) ≤ C.L ^ d.e * C.L ^ (l - 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos (h.large hU))
  -- the margin lies in the support of the root
  have hW : siteNbhd (ℓ.Ω l ∩ siteNbhd X (20 * C.M * C.L ^ l)) (C.M * C.L ^ (l - 1)) ⊆
      d.W.sites := by
    rcases Nat.lt_or_ge l 2 with hl₂ | hl₂
    · rw [show l - 1 = 0 by omega, pow_zero, mul_one]
      rcases Nat.eq_zero_or_pos l with rfl | hl₁
      · refine subset_trans ?_ (h.reading hU)
        rw [pow_zero, mul_one]
        refine ((siteNbhd_mono (inter_subset_right.trans (siteNbhd_mono hXs le_rfl)) le_rfl).trans
          (siteNbhd_siteNbhd_subset _ _ _)).trans (siteNbhd_mono Subset.rfl ?_)
        calc 20 * C.M + C.M = C.M * 21 := by ring
          _ ≤ C.M * C.L := Nat.mul_le_mul_left _ hL
      · obtain rfl : l = 1 := by omega
        exact (siteNbhd_mono (hdom hlm) (Nat.le_mul_of_pos_right _ C.L_pos)).trans (h.collar hU)
    · refine fun x hx ↦ ((d.D.Ω_anti (by omega : 1 ≤ l - 1)).trans d.W.Ω_one_subset) ?_
      obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
      refine (d.D.sep (l - 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
        (show y ∈ d.D.Ω (l - 1 + 1) by rw [Nat.sub_add_cancel (by omega)]; exact hdom hlm hy)
        (hxy.trans (hblock.trans ?_))
      rw [mul_assoc]
      exact (Nat.le_mul_of_pos_left _ (NeZero.pos R)).trans (Nat.le_succ _)
  have hreg := GField.isRegularOn_of_mem_regularFields (D := d.D.truncate l) (NeZero.pos R) hl
    (X := ℓ.Ω l ∩ siteNbhd X (20 * C.M * C.L ^ l))
    (by rw [DomainSeq.truncate_Ω_of_le le_rfl]; exact hdom hlm) hblock hW
    (mul_nonneg (mul_nonneg (by positivity) A.K.B₃_nonneg) ha)
    (h.mem_regularFields_truncate hK hl ha hαa hc hs) d.U
  rwa [SupportField.extend_restrict] at hreg

end Root

/-- **The condition (E2) at a minimiser root** (Core `def:evaluation-pairs`(i), (E2);
`prop:lower-scale-chain`, "The second family"): for a block size which is not too small, on a part
`X` of the set of an admissible root of the order `m` in the support of its label, and for a
sequence `Ω'` contained in that of the label of the root up to the scale `j ≤ m`, the base of the
root and its transforms by gauge transformations with values in `G` have the gauges of (E2) with all
radii `r_l` which are not small against the plaquette numbers `α_l` of the root. -/
theorem exists_hasLayerGauges_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ} (hL : 21 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧ ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM →
      ∀ {A : ConstructionNumbers C G}, A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {Y : Finset (Site C.size)}, d.IsAdmissible ℓ m Y →
      ∀ {j : ℕ}, j ≤ m → j ≤ C.k → ∀ {Ω' : ℕ → Finset (Site C.size)}, (∀ l ≤ j, Ω' l ⊆ ℓ.Ω l) →
      ∀ {X : Finset (Site C.size)}, X ⊆ Y → X ⊆ ℓ.support →
      ∀ {x r : ℕ → ℝ} {Br : ℝ}, 0 ≤ Br → (∀ l ≤ j, 0 ≤ r l) →
        (∀ l ≤ j, 0 ≤ x l ∧ d.α l ≤ x l ∧
          (C.L : ℝ) ^ 2 * x l ≤ regAvgSmallConst G A.boundary.r C.L ∧
          2 * ((C.L : ℝ) ^ 2 * x l) ≤ A.K.εStar A.Kd A.boundary.eMc ∧
          C.M * (2 * (C.L : ℝ) ^ 5 * A.K.B₃ * x l) ≤ c ∧
          B * (2 * (C.L : ℝ) ^ 5 * A.K.B₃ * x l) ≤ Br * r l) →
      ∀ u : Site C.size → G.carrier, HasLayerGauges C G Br Ω' j X r (d.U.gauge u).toConfig := by
  obtain ⟨m₀, c, B, hc, hB, H⟩ := exists_hasLayerGauges_of_isRegularOn (G := G)
    G.lieInput_of_compactSpace (by omega : 5 ≤ L)
  refine ⟨m₀, c, B, hc, hB, ?_⟩
  intro C hCL hCe A hK R _ d n m ℓ Y h j hjm hj Ω' hΩ X hXY hX x r Br hBr hr hx u
  have hV : HasLayerGauges C G Br Ω' j X r d.U.toConfig := by
    by_cases hU : SupportField.restrict d.W.sites d.U = 1
    · -- the trivial base
      refine (HasLayerGauges.one hBr hr).congr fun e he ↦ ?_
      exact (congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        (congrFun hU ⟨e, bondsIn_mono (hXY.trans h.support) he⟩)).symm
    · refine H hCL hCe hj (t := fun l ↦ 2 * (C.L : ℝ) ^ 5 * A.K.B₃ * x l) (fun l hl ↦ ?_)
        (fun l hl ↦ (hx l hl).2.2.2.2.1) (fun l hl ↦ (hx l hl).2.2.2.2.2) fun l hl ↦ ?_
      · exact mul_nonneg (mul_nonneg (by positivity) A.K.B₃_nonneg) (hx l hl).1
      · obtain ⟨h₀, h₁, h₂, h₃, -, -⟩ := hx l hl
        have hreg := h.isRegularOn_class hK hU (hL.trans_eq hCL.symm) (hl.trans hjm)
          (hl.trans hj) hXY hX h₀ h₁ h₂ h₃
        rw [show (C.L : ℝ) ^ 3 * (2 * (C.L : ℝ) ^ 2 * A.K.B₃ * x l) =
          2 * (C.L : ℝ) ^ 5 * A.K.B₃ * x l by ring] at hreg
        exact hreg.mono (siteNbhd_mono (inter_subset_inter_right (hΩ l hl)) le_rfl)
  exact hV.gauge u

end CoreLean.WilsonLoop

end
