module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.LabelTermSets
public import CoreLean.WilsonLoop.Core.LeftBehindAssembly
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.RLabel

/-!
# The terms which the components leave behind

Core `def:left-behind`: the terms `𝖥(Y_ι)` and the lumped terms `𝖥_X` of an operation, as functions
of a pair and of the fields of the term.  `Core/LeftBehindAssembly.lean` says which pieces enter at
an index domain; this file gives the values.

## Main definitions

* `Label.LeftBehindPoint`: what the terms are read at: the pair, the rotation and the boundary
  fields of the term which is formed, and the fields of the label and of the components.
* `Label.LeftBehindEntries`: the entries which are formed elsewhere.
* `Label.attachedNumber`, `Label.stageConstant`: the numbers of (K0) and the constants of (K6).
* `Label.outerPieces`: the cubes of `π_n` outside all the inner parts.
* `Label.AreSmallOld.outerWeight`, `.stageFactor`, `.boxFactor`: the functions (K5), (K6), (K7).
* `Label.AreSmallOld.leftBehindValues`, `.leftBehindTerm`, `.lumpedTerm`: the values, `𝖥(Y_ι)` and
  `𝖥_X`.

## Main statements

* `Label.AreSmallOld.sum_attachedNumber`: **the numbers (K0) add up to the difference of the numbers
  of the two terms**, for numbers which are local as in `def:local-density`(L).
* `Label.AreSmallOld.sum_innerAction_add_sum_cubeAction`: the first summands of the Wilson parts and
  the functions `T_Δ` add up to the action of the old term.
* `Label.AreSmallOld.wilsonPartOf_eq_innerAction_add`: the Wilson part is its first summand at the
  domains of the body and three others, as `LeftBehindValues.IsAtNewBackground` asks.
* `Label.AreSmallOld.sum_leftBehindTerm`: **the terms add up to the difference of the exponents**
  (`prop:r-local-terms`(i)), where the pieces of every term add up to its value.
* `Label.AreSmallOld.cellConfig_bodyRegions`: on a body a cell term is read at `c₃^full`.

## Implementation notes

* **The representative.**  The Core reads a term at the representative `(R, 𝕁_R)` of the third
  configuration, at the rotation `tκg`.  Here it is read at `(c₁, J(c₁))` itself, at the rotation
  `κg`: the two arguments differ by the gauge transformation `t`, and the terms are invariant
  (`TermAction.termAt_gauge`).  This holds also for the relic terms of regions outside the
  components, for which the Core takes another representative of the same value
  (`eq:kept-rotation`).
* **The terms at the pair** are those of the new action: a common term is the same function where
  both are defined (`TermAction.IsSameTerm`).
* **The entries formed elsewhere** (`LeftBehindEntries`) are plain data.  `outerForm` and
  `boxRemainder` stand for objects which are not yet formed at a complex configuration.

## References

* Core `def:left-behind`, `def:term-pieces`, `def:wilson-part`, `eq:read-boundary-field`,
  `def:component-weight`, `eq:box-density`, `def:local-density`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The relics of order `n` are outputs of the operation. In Core `def:lower-cells`(ii)
and `def:left-behind` only earlier relics enter (K1)–(K3). Use the order of the
region since `TermIndex.scale` is zero on every relic. -/
def TermIndex.IsTopRelic {C : CubeSystem} (n : ℕ) : TermIndex C → Prop
  | .relic r _ => r.1 = n
  | _ => False

open Classical in
/-- Split off the relics of the current order from the effective action
(Core `def:left-behind`, `prop:r-local-terms`(i)). -/
theorem TermAction.sum_except_topRelics {C : CubeSystem} {n : ℕ} {Q : Type*}
    (T : TermAction N C Q) (ℓ : Label C n) (f : TermIndex C → ℂ) :
    ∑ i ∈ T.terms ℓ with ¬ i.IsTopRelic n, f i = ∑ i ∈ T.terms ℓ, f i -
      ∑ r ∈ ℓ.relics.attach with r.1.1 = n, f (.relic r.1 (ℓ.relic_scale_le_k r.2)) := by
  classical
  rw [eq_sub_iff_add_eq, add_comm]
  conv_rhs => rw [← sum_filter_add_sum_filter_not _ (TermIndex.IsTopRelic n)]
  congr 1
  rw [sum_filter, sum_filter, T.sum_terms ℓ, sum_eq_zero (s := univ), zero_add]
  · refine sum_congr rfl fun r _ ↦ ?_
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  intro j _
  refine sum_eq_zero fun i hi ↦ ite_eq_right fun hr ↦ ?_
  have hs := T.scale_of_mem_scaleTerms ℓ hi
  cases i <;> simp_all only [TermIndex.IsTopRelic, TermIndex.scale, Nat.zero_ne_add_one]

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-! ### The point and the entries -/

/-- **What the terms which the components leave behind are read at** (Core `def:left-behind`): "the
functions of the pair on `Y_ι^{∼3}` and of the fields of the components of `𝒳` in it", with the
rotation, the boundary fields, the fluctuation fields and the pending variables of the term which is
formed (Core `def:term-pieces`(iii)). -/
structure LeftBehindPoint (ℓ : Label C n) (P : OperationParams) {G : GaugeGroup N}
    (hG : G.LieInput) (Q : Type*) where
  /-- The pair `P = (𝐔, 𝐉)`, in a frame. -/
  frame : PairFrame N C.size
  /-- The rotation `g` of the term which is formed. -/
  rotation : Site C.size → GLN
  /-- The boundary fields `h_i` of the term which is formed. -/
  boundary : ScaleForms N C.size
  /-- The fluctuation fields `A'_{i-1}`, at the scale `i`. -/
  fields : ScaleForms N C.size
  /-- The pending variables. -/
  pending : Q
  /-- The field `F` of the label in a component. -/
  old : Finset (C.pi n ℓ.ord_le).Idx → Data G C.toScales
  /-- The field `B'` of the box of a component. -/
  box : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ
  /-- The coordinates `g_jB_j` of the stages in a component. -/
  coord : ∀ X, ℓ.StageCoordinates P X hG

/-- The fields of the components, as the chain reads them. -/
def LeftBehindPoint.componentFields {ℓ : Label C n} {P : OperationParams} {G : GaugeGroup N}
    {hG : G.LieInput} {Q : Type*} (p : ℓ.LeftBehindPoint P hG Q)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : ComponentFields C n P G :=
  ⟨p.old X, p.box X, (p.coord X).toForms⟩

/-- The chain and the functions (K6) read the same coordinates of the stages. -/
theorem LeftBehindPoint.starForms_componentFields {ℓ : Label C n} {P : OperationParams}
    {G : GaugeGroup N} {hG : G.LieInput} {Q : Type*} (p : ℓ.LeftBehindPoint P hG Q)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    (p.componentFields X).starForms ℓ X = (p.coord X).toForms := by
  funext m hm μ y
  by_cases h : (μ, y) ∈ (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds
  · exact Set.indicator_of_mem (mem_coe.2 h) _
  · exact (Set.indicator_of_notMem (fun h' ↦ h (mem_coe.1 h')) _).trans
      (lieForm_apply_of_notMem _ h).symm

variable (N) in
/-- **The entries of `def:left-behind` which are formed elsewhere**, as data. -/
structure LeftBehindEntries (ℓ : Label C n) (A : Type*) where
  /-- The frames of the pairs of the chain on given domains (Core `def:chain-fields`), which are
  constrained by `Label.AreSmallOld.AreRegionFrames`. -/
  frames : ℓ.ChainRegions → ℓ.ChainParameters → ChainFrames N C.size
  /-- The rotation `κg` at which a term is read at `c₁` (Core `def:term-pieces`(iii)): `u_𝐔 g`, with
  the gauge of the argument (`lem:argument-gauge`), outside the components, and `1` in them. -/
  rotation : ℓ.ChainRegions → Site C.size → GLN
  /-- The boundary fields at which a term is read at `c₁` (Core `def:term-pieces`(iii)): `h^c` of
  `eq:read-boundary-field` outside the components, and the boundary field of `c₁`,
  `eq:covariant-boundary-field`, in them.  A term of the scale `j` reads `(h_{i+1})_{i < j}`, as in
  `IsBoundaryField`. -/
  boundary : ℓ.ChainRegions → ℓ.ChainParameters → ScaleForms N C.size
  /-- The numbers `e(i, □; 𝔥)` (Core `def:local-density`(L)). -/
  number : C.HistorySlot n ℓ.ord_le → (C.HistorySlot n ℓ.ord_le → A) → ℂ
  /-- **Placeholder** for the quadratic form `A ↦ ⟨A, 𝔨_Z(𝐔) A⟩` of the scale `j` and of a component
  `Z` at a configuration `𝐔` (Core `def:component-weight`(v)). -/
  outerForm : ℕ → Finset (Site C.size) → Config N C.size → Form1 N C.size → ℂ
  /-- **Placeholder** for the function `I^r_X` at complex averages of the order `n` (Core
  `eq:box-density`, `prop:box-denominator`).  At a field with values in `G` it is
  `Label.boxRemainder` (`Label.LeftBehindEntries.ExtendsBoxRemainder`). -/
  boxRemainder : Finset (C.pi n ℓ.ord_le).Idx → Config N (C.cellNum n) → ℂ

/-! ### The numbers (K0) -/

section Numbers

variable (ℓ : Label C n) {A : Type*} (a₀ : A) (𝔥 : C.HistorySlot n ℓ.ord_le → A)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (w : ℕ)

open Classical in
/-- **The index `𝔥` of the term in which the components are regions of small fields** (Core
`def:left-behind`(K0)): that of the term, and trivial at the pairs whose cubes lie in a
component. -/
def clearedIndex (q : C.HistorySlot n ℓ.ord_le) : A :=
  if ∃ X ∈ 𝒳, q.sites ⊆ (C.pi n ℓ.ord_le).unionSites X then a₀ else 𝔥 q

/-- **The pair `q = (i, □)` is attached to `X`** (Core `def:left-behind`(K0)): the enlargement of
its cube by `w` layers of cubes of `𝗋_n`, `w` the width of the density, meets `X`. -/
def IsAttached (q : C.HistorySlot n ℓ.ord_le) (X : Finset (C.pi n ℓ.ord_le).Idx) : Prop :=
  ¬ Disjoint ((C.r n ℓ.ord_le).enlargeSites w q.sites) ((C.pi n ℓ.ord_le).unionSites X)

open Classical in
/-- **The number `𝖪_X`** (Core `def:left-behind`(K0)). -/
def attachedNumber (e : C.HistorySlot n ℓ.ord_le → (C.HistorySlot n ℓ.ord_le → A) → ℂ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  ∑ q ∈ univ.filter fun q ↦ ℓ.IsAttached w q X, (e q (ℓ.clearedIndex a₀ 𝔥 𝒳) - e q 𝔥)

variable {w} in
/-- The set which a local number reads lies in the enlargement by cubes of `𝗋_n`. -/
theorem nbhd_subset_enlargeSites (q : C.HistorySlot n ℓ.ord_le) :
    q.nbhd w ⊆ (C.r n ℓ.ord_le).enlargeSites w q.sites := by
  have hdvd := (C.m_side_dvd_s q.succ_le).trans q.side_dvd
  have hsites : q.sites = (C.m ((q.1 : ℕ) + 1) q.succ_le).unionSites (CubeGrid.refine
      (C.m ((q.1 : ℕ) + 1) q.succ_le) (C.s ((q.1 : ℕ) + 1) q.succ_le) {q.2}) := by
    rw [CubeGrid.unionSites_refine (C.m_side_dvd_s q.succ_le), CubeGrid.unionSites_singleton]
    rfl
  obtain rfl | hw := Nat.eq_zero_or_pos w
  · exact hsites.symm.subset.trans (CubeGrid.subset_enlargeSites _ _ _)
  · rw [CubeSystem.HistorySlot.nbhd, ← CubeGrid.enlargeSites_unionSites, ← hsites]
    exact CubeGrid.enlargeSites_subset_of_dvd hdvd hw _

variable {ℓ a₀ 𝔥 𝒳 w}

/-- **A pair is attached to at most one component** (Core `def:left-behind`(K0), by
`def:treated-components`(v)). -/
theorem AreSmallOld.eq_of_isAttached {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hw : w ≤ P.width) {q : C.HistorySlot n ℓ.ord_le} {X X' : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) (hX' : X' ∈ 𝒳) (h : ℓ.IsAttached w q X) (h' : ℓ.IsAttached w q X') :
    X' = X := by
  -- the cube of `𝗋_n` which contains the cube of the pair lies in the enlargement of `X`
  have key {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ 𝒳) (h : ℓ.IsAttached w q Y) :
      q.parent ∈ Cubes.enlargeIter w (CubeGrid.cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) Y) := by
    obtain ⟨x, hx, hxY⟩ := not_disjoint_iff.1 h
    have hsub : q.sites ⊆ (C.r n ℓ.ord_le).unionSites {q.parent} :=
      CubeSystem.HistorySlot.sites_subset_iff.2 (mem_singleton_self _)
    have hx' := (C.r n ℓ.ord_le).enlargeSites_mono w hsub hx
    rw [CubeGrid.enlargeSites_unionSites] at hx'
    rw [← (h𝒳 Y hY).unionSites_cover] at hxY
    obtain ⟨d, hd, hdx⟩ := Cubes.mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx')
    obtain rfl := mem_singleton.1 hd
    exact Cubes.mem_enlargeIter.2 ⟨_, CubeGrid.mem_unionSites.1 hxY, hdx.symm⟩
  by_contra hne
  exact disjoint_left.1 ((h𝒳 X hX).free X' (h𝒳 X' hX').mem_largeComponents hne)
    (Cubes.enlargeIter_mono_left (by omega) _ (key hX h))
    (Cubes.enlargeIter_mono_left hw _ (key hX' h'))

/-- **The numbers (K0) add up to the difference of the numbers of the two terms** (Core
`def:left-behind`(K0), the proof of `prop:r-local-terms`(i)), for numbers which depend on the index
in `□^{∼w}` only (`def:local-density`(L)). -/
theorem AreSmallOld.sum_attachedNumber {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hw : w ≤ P.width) {e : C.HistorySlot n ℓ.ord_le → (C.HistorySlot n ℓ.ord_le → A) → ℂ}
    (he : ∀ q 𝔥 𝔥', C.AgreeOn (q.nbhd w) 𝔥 𝔥' → e q 𝔥 = e q 𝔥') :
    ∑ X ∈ 𝒳, ℓ.attachedNumber a₀ 𝔥 𝒳 w e X =
      ∑ q, e q (ℓ.clearedIndex a₀ 𝔥 𝒳) - ∑ q, e q 𝔥 := by
  classical
  have hdisj : (𝒳 : Set (Finset (C.pi n ℓ.ord_le).Idx)).PairwiseDisjoint
      fun X ↦ univ.filter fun q ↦ ℓ.IsAttached w q X := fun X hX X' hX' hne ↦
    disjoint_left.2 fun q hq hq' ↦
      hne (h𝒳.eq_of_isAttached hw hX' hX (mem_filter.1 hq').2 (mem_filter.1 hq).2)
  unfold attachedNumber
  rw [← sum_biUnion hdisj, ← sum_sub_distrib]
  refine sum_subset (subset_univ _) fun q _ hq ↦ sub_eq_zero.2 (he q _ _ fun q' hq' ↦ ?_)
  refine ite_eq_right ?_
  rintro ⟨X, hX, hq'X⟩
  obtain ⟨x, hx⟩ := q'.sites_nonempty
  exact hq (mem_biUnion.2 ⟨X, hX, mem_filter.2 ⟨mem_univ _, fun h ↦
    disjoint_left.1 h (ℓ.nbhd_subset_enlargeSites q (hq' hx)) (hq'X hx)⟩⟩)

end Numbers

/-! ### The functions of a component -/

section StageConstant

variable (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
  {G : GaugeGroup N}

/-- The bonds of `𝖼_out^{(j)}` with an end in `X ∖ Λ_{j+1}` (Core `def:left-behind`(K6)): the bonds
of `𝖼(Ω_{j+1})` with an end outside `Λ_{j+1}`, and with an end in `X ∖ Λ_{j+1}`. -/
def outerCentralBonds (j : ℕ) (hj : j < n) : Finset (Fin 4 × Site (C.cellNum (j + 1))) :=
  (C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)) \
    C.bondsWithin (j + 1) (hj.trans_le ℓ.ord_le) (ℓ.Λ (j + 1))) ∩
      C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le)
        ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Λ (j + 1))

/-- **The constants of a stage in `𝖦_X`** (Core `def:left-behind`(K6)):
`log z_{out,0}^{(j)}(X) - (L⁴ - 1) #𝖯_j log z_j`, with `z_{out,0}^{(j)}(X)` the product of
`L^{3 dim 𝔤}` over `outerCentralBonds` and `z_j = z(g_j, ε_j)`. -/
def stageConstant (hG : G.LieInput) [CompactSpace G.carrier] (𝔫 : StageNumbers C G) (j : ℕ)
    (hj : j < n) : ℝ :=
  #(ℓ.outerCentralBonds X j hj) *
      (3 * Module.finrank ℝ (GaugeGroup.LieSpace hG) * Real.log C.L) -
    (C.L ^ 4 - 1 : ℕ) * #(ℓ.stageGaugePoints P X j hj) *
      Real.log (gaugeNormalisation G (𝔫.g j) (𝔫.ε j).toReal)

end StageConstant

variable {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

variable (ℓ P) in
/-- **The function `I^r_X` at complex averages extends the real one**: the condition on the
placeholder `LeftBehindEntries.boxRemainder`. -/
def LeftBehindEntries.ExtendsBoxRemainder {A : Type*} (e : LeftBehindEntries N ℓ A)
    (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) : Prop :=
  ∀ X (V : GField G (C.cellNum n)),
    e.boxRemainder X V.toConfig = ℓ.boxRemainder P X 𝔫 (R X) s 𝔫.cubeTest.hG V

variable (ℓ 𝒳) in
open Classical in
/-- **The cubes `Δ` of `π_n` outside all the inner parts** `X^∼` (Core `def:left-behind`(K4)). -/
def outerPieces : Finset (C.pi n ℓ.ord_le).Idx :=
  univ.filter fun Δ ↦ ∀ X ∈ 𝒳, Disjoint ((C.pi n ℓ.ord_le).sites Δ) (ℓ.componentNbhd X 1)

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The inner parts and the cubes outside them partition the lattice.** -/
theorem AreSmallOld.sum_indicator_add_sum_indicator {P : OperationParams}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (f : Site C.size → ℝ) :
    ∑ X ∈ 𝒳, (ℓ.componentNbhd X 1 : Set (Site C.size)).indicator f +
      ∑ Δ ∈ ℓ.outerPieces 𝒳, ((C.pi n ℓ.ord_le).sites Δ : Set (Site C.size)).indicator f = f := by
  classical
  -- the inner parts are unions of cubes of `π_n`, and disjoint
  have hunion (X : Finset (C.pi n ℓ.ord_le).Idx) :
      (C.pi n ℓ.ord_le).IsUnion (ℓ.componentNbhd X 1) :=
    (CubeGrid.isUnion_enlargeSites _ 1 _).of_dvd (C.pi_side_dvd_r ℓ.ord_le)
  have hbody {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size}
      (hx : x ∈ ℓ.componentNbhd X 1) : (C.pi n ℓ.ord_le).cubeOf x ∈ ℓ.bodyCubes X 0 :=
    CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
      ⟨x, CubeGrid.enlargeSites_mono_left _ (by norm_num) _ hx, rfl⟩
  funext x
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [Set.indicator_apply, mem_coe, CubeGrid.mem_sites]
  rw [sum_ite_eq]
  by_cases hx : ∃ X ∈ 𝒳, x ∈ ℓ.componentNbhd X 1
  · obtain ⟨X, hX, hxX⟩ := hx
    rw [sum_eq_single_of_mem X hX fun X' hX' hne ↦ ite_eq_right fun hx' ↦
        disjoint_left.1 (h𝒳.disjoint_bodyCubes hX hX' hne) (hbody hxX) (hbody hx'),
      ite_eq_left hxX, ite_eq_right, add_zero]
    exact fun h ↦ disjoint_left.1 ((mem_filter.1 h).2 X hX) (CubeGrid.mem_sites_cubeOf x) hxX
  · push Not at hx
    rw [sum_eq_zero fun X hX ↦ ite_eq_right (hx X hX), zero_add, ite_eq_left]
    refine mem_filter.2 ⟨mem_univ _, fun X hX ↦ disjoint_left.2 fun y hy hyX ↦ hx X hX ?_⟩
    exact hunion X y hyX ((CubeGrid.mem_sites.1 hy).symm ▸ CubeGrid.mem_sites_cubeOf x)

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (φ : ℕ → Site C.size → ℝ)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) {κ : ℝ}
  {𝒟 : FieldDomains C}
  (E : ChainFamilies h𝒳 hL 𝔫.toBoundaryParams κ 𝒟) {A Q : Type*} (e : LeftBehindEntries N ℓ A)
  (p : ℓ.LeftBehindPoint P.toOperationParams 𝔫.cubeTest.hG Q)
  (T T' : TermAction N C Q) (D : DensityCouplings N C) (ℓ' : Label C n)
  (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))
  (a₀ : A) (𝔥 : C.HistorySlot n ℓ.ord_le → A) (w : ℕ)
  (𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-- **The third configuration `c₁[P; f; t]` of the chain on the domains `𝒴`**, with the frames of
the entries. -/
def chainConfig (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) : Config N C.size :=
  h𝒳.regionConfig hL 𝔫 R s 𝒵 E p.frame p.componentFields 𝒴 t (e.frames 𝒴 t)

/-- **The argument of a term at the third configuration** (Core `def:term-pieces`(iii)): the pair
`(c₁, J(c₁))`, the fluctuation fields and the pending variables, the rotation `κg` and the boundary
fields of the entries. -/
def chainArgument (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) : TermArgument N C.size Q where
  config := h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t
  entry := current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t)
  fields := p.fields
  pending := p.pending
  rotation := e.rotation 𝒴
  boundary := e.boundary 𝒴 t

/-- **The minimiser of the argument of the chain on the domains `𝒴`** (Core
`def:chain-entries`(ii)), at which a cell term is read at the pair: the minimiser in the axial gauge
of the new sequence localised to `Y₃`, for the averages of `𝐔` on all the bonds of its layers. -/
def cellConfig (𝒴 : ℓ.ChainRegions) : Config N C.size :=
  (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites 𝒴.third)).centredMinimiser
    𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites 𝒴.third ∩ ℓ.chainNewSupport 𝒳) 𝒵.full
      (C.complexAverages p.frame.pairConfig)

omit [CompactSpace G.carrier] in
/-- On the domains of a body it is `c₃^full`. -/
theorem cellConfig_bodyRegions (X : Finset (C.pi n ℓ.ord_le).Idx) :
    h𝒳.cellConfig hL 𝔫 𝒵 p (ℓ.bodyRegions X) = h𝒳.fullConfig hL 𝔫 X 𝒵 p.frame.pairConfig :=
  rfl

/-- **The argument of a term at the pair** (Core `def:left-behind`(K1), (K3)): the pair itself, and
for a cell term the minimiser of the argument of the chain with its current. -/
def pairArgument (i : TermIndex C) (𝒴 : ℓ.ChainRegions) : TermArgument N C.size Q :=
  match i with
  | .cell _ _ _ => ⟨h𝒳.cellConfig hL 𝔫 𝒵 p 𝒴, current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
      (h𝒳.cellConfig hL 𝔫 𝒵 p 𝒴), p.fields, p.pending, p.rotation, p.boundary⟩
  | _ => ⟨p.frame.pairConfig, p.frame.pairEntry (C.spacing 0 : ℂ), p.fields, p.pending, p.rotation,
      p.boundary⟩

/-- **The first summand of `𝖶_X`** (Core `def:wilson-part`) at the third configuration on given
domains: `-A(g''_n(·)⁻²χ_𝖻, c₁)`, `χ_𝖻` the indicator of the plaquettes based in `X^∼`. -/
def innerAction (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) :
    ℂ :=
  -weightedAction ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator (invCouplingSq 𝔫.g φ n))
    (h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t)

/-- **The function `T_Δ = -A(g''_n(·)⁻²χ_Δ, ·)`** of a cube `Δ` of `π_n` (Core
`def:left-behind`(K4)) at the third configuration. -/
def cubeAction (Δ : (C.pi n ℓ.ord_le).Idx) (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) : ℂ :=
  -weightedAction (((C.pi n ℓ.ord_le).sites Δ : Set (Site C.size)).indicator
    (invCouplingSq 𝔫.g φ n)) (h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t)

/-- **The weights (K5) of the outer variables** of a component (Core `def:left-behind`), at the
third configuration of its body: `-½ ∑_{j=h}^{n-1} ⟨A'_j, 𝔨_{Z_{j+1} ∩ X}(c₁) A'_j⟩`. -/
def outerWeight (X : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  -(1 / 2) * ∑ j ∈ Finset.Ico (P.oldOrder n) n,
    e.outerForm j (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)
      (h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p (ℓ.bodyRegions X) (ℓ.bodyOnes X)) (p.fields (j + 1))

open Classical in
/-- **The function `𝖦_X`** (Core `def:left-behind`(K6)): `Label.IsSmallOld.pairStageSum` at the data
of the last stage of the pair, and the constants of the stages. -/
def stageFactor (X : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  if hX : X ∈ 𝒳 then
    (h𝒳 X hX).pairStageSum hL 𝔫 (𝒵.label X) (p.coord X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages p.frame.pairConfig n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages p.frame.pairConfig n)) (p.box X) (p.old X).toComplex) +
    ((∑ m : Fin P.depth, ℓ.stageConstant P.toOperationParams X 𝔫.cubeTest.hG 𝔫 (P.oldOrder n + m)
      ((h𝒳 X hX).isActive.oldOrder_add_lt m.2) : ℝ) : ℂ)
  else 0

open Classical in
/-- **The function (K7)** of a component (Core `def:left-behind`): `I^r_X` at the averages of the
pair, and `c_X` (`Label.boxGaussianLog`) if `X` is in the first class `𝒳₁`. -/
def boxFactor (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℂ :=
  e.boxRemainder X (C.complexAverages p.frame.pairConfig n) +
    if X ∈ 𝒳₁ then ((ℓ.boxGaussianLog P X 𝔫 (R X) 𝔫.cubeTest.hG : ℝ) : ℂ) else 0

open Classical in
/-- **The values from which `𝖥(Y_ι)` is assembled** (Core `def:left-behind`), for the terms of the
action `T` of the label `ℓ` and of the action `T'` of the new label `ℓ'`, with the families `D`, on
the sets `𝔘` and `𝔓` of pairs of the two families. Both lists omit
relics of order `n` as in `def:lower-cells`(ii). -/
def leftBehindValues : ℓ.LeftBehindValues (TermIndex C) where
  both := (T.commonTerms T' D ℓ ℓ' (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓).filter
    fun i ↦ ¬ i.IsTopRelic n
  oldOnly := (T.ownTerms T' D ℓ ℓ' (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓).filter
    fun i ↦ ¬ i.IsTopRelic n
  newOnly := (T'.ownTerms T D ℓ' ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓).filter
    fun i ↦ ¬ i.IsTopRelic n
  reading := T.readingSet ℓ (𝒳.biUnion id)
  newDomain := T'.termDomain ℓ'
  newReading := T'.readingSet ℓ' (𝒳.biUnion id)
  atChain i 𝒴 t := T.termAt D ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i
    (h𝒳.chainArgument hL 𝔫 R s 𝒵 E e p 𝒴 t)
  atPair i 𝒴 := T'.termAt D ℓ' (C.spacing 0 : ℂ) 𝔫.cubeTest.hG i (h𝒳.pairArgument hL 𝔫 𝒵 p i 𝒴)
  innerAction := h𝒳.innerAction hL 𝔫 R s φ 𝒵 E e p
  wilson X := h𝒳.wilsonPartOf hL 𝔫 R s X φ 𝒵 E p.frame p.componentFields (ℓ.bodyOnes X)
    (e.frames (ℓ.bodyRegions X) (ℓ.bodyOnes X))
  cubeAction := h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E e p
  outer := ℓ.outerPieces 𝒳
  component X := ℓ.attachedNumber a₀ 𝔥 𝒳 w e.number X + h𝒳.outerWeight hL 𝔫 R s 𝒵 E e p X +
    h𝒳.stageFactor hL 𝔫 R s 𝒵 p X + boxFactor 𝔫 R e p 𝒳₁ X

/-- **The term `𝖥(Y_ι, ·)` which the components leave behind** (Core `def:left-behind`). -/
def leftBehindTerm (Y : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  (h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁).term 𝒳 Y

/-- **The lumped term `𝖥_X`** of a component (Core `def:left-behind`): the sum of the terms
`𝖥(Y_ι, ·)` with `Y_ι ⊂ 𝖻_X`. -/
def lumpedTerm (X : Finset (C.pi n ℓ.ord_le).Idx) : ℂ :=
  (h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁).lumped 𝒳 X

/-! ### Consistency -/

variable {hL 𝔫 R s φ 𝒵 E e p h𝒳}

/-- **The Wilson part is its first summand at the domains of the body and the three others** (Core
`def:wilson-part`): the condition `LeftBehindValues.IsAtNewBackground.wilson_eq`. -/
theorem wilsonPartOf_eq_innerAction_add {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    h𝒳.wilsonPartOf hL 𝔫 R s X φ 𝒵 E p.frame p.componentFields (ℓ.bodyOnes X)
        (e.frames (ℓ.bodyRegions X) (ℓ.bodyOnes X)) =
      h𝒳.innerAction hL 𝔫 R s φ 𝒵 E e p X (ℓ.bodyRegions X) (ℓ.bodyOnes X) +
        (((𝔫.g n ^ 2)⁻¹ : ℝ) * weightedAction
            ((ℓ.componentNbhd X 1 : Set (Site C.size)).indicator 1)
            (h𝒳.fullConfig hL 𝔫 X 𝒵 p.frame.pairConfig) +
          ((𝔫.g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X)
            (𝒵.boxConfig 𝔫 R s X p.frame.pairConfig) -
          ((𝔫.g n ^ 2)⁻¹ : ℝ) * plaquetteAction (ℓ.boxActionWeight X)
            (𝒵.freeConfig 𝔫 X p.frame.pairConfig)) := by
  rw [innerAction, chainConfig, regionConfig_bodyRegions hX, wilsonPartOf, wilsonPart]
  ring

/-- **The first summands of the Wilson parts and the functions `T_Δ` add up to the action of the old
term** (Core `def:left-behind`(K4)), at one configuration: the inner parts and the cubes outside
them partition the lattice. -/
theorem sum_innerAction_add_sum_cubeAction (𝒴 : ℓ.ChainRegions) (t : ℓ.ChainParameters) :
    ∑ X ∈ 𝒳, h𝒳.innerAction hL 𝔫 R s φ 𝒵 E e p X 𝒴 t +
        ∑ Δ ∈ ℓ.outerPieces 𝒳, h𝒳.cubeAction hL 𝔫 R s φ 𝒵 E e p Δ 𝒴 t =
      -weightedAction (invCouplingSq 𝔫.g φ n) (h𝒳.chainConfig hL 𝔫 R s 𝒵 E e p 𝒴 t) := by
  simp only [innerAction, cubeAction]
  rw [sum_neg_distrib, sum_neg_distrib, ← neg_add, ← weightedAction_sum, ← weightedAction_sum,
    ← weightedAction_add, h𝒳.sum_indicator_add_sum_indicator]

omit [NeZero N] in
/-- **At averages with values in `G` the function (K7) is `I^r_X`, with `c_X` in the first class**
(Core `eq:box-density`), if the placeholder extends the real function. -/
theorem boxFactor_eq {𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (he : e.ExtendsBoxRemainder ℓ P 𝔫 R s) {V : GField G (C.cellNum n)}
    (hV : C.complexAverages p.frame.pairConfig n = V.toConfig)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    boxFactor 𝔫 R e p 𝒳₁ X = ((ℓ.boxRemainder P X 𝔫 (R X) s 𝔫.cubeTest.hG V +
      open Classical in if X ∈ 𝒳₁ then ℓ.boxGaussianLog P X 𝔫 (R X) 𝔫.cubeTest.hG else 0 : ℝ) :
        ℂ) := by
  rw [boxFactor, hV, he X V]
  split_ifs <;> push_cast <;> rfl

variable {T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁}

omit [NeZero N] in
/-- **The reading set of an old term lies in at most one body** (Core `def:left-behind`): the
condition `LeftBehindValues.IsAtNewBackground.body_unique`. -/
theorem eq_of_readingSet_subset_bodyCubes {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {i : TermIndex C} (hi : i ∈ T.terms ℓ)
    {K X X' : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hX' : X' ∈ 𝒳)
    (h : T.readingSet ℓ K i ⊆ ℓ.bodyCubes X 0) (h' : T.readingSet ℓ K i ⊆ ℓ.bodyCubes X' 0) :
    X = X' := by
  obtain ⟨c, hc'⟩ := (TermAction.isConn_termDomain hi).nonempty
  have hc := TermAction.termDomain_subset_readingSet (K := K) i hc'
  by_contra hne
  exact disjoint_left.1 (h𝒳.disjoint_bodyCubes hX' hX hne) (h' hc) (h hc)

open Classical in
/-- **The terms which the components leave behind add up to the difference of the exponents** (Core
`prop:r-local-terms`(i)): the old terms with the values `V` less the new ones with the values `V'`,
each excluding its order-`n` relics, the Wilson parts, (K0), (K5), (K6), (K7), and the actions
of the cubes outside the inner parts, where the pieces add up to the values of their terms
(`LeftBehindValues.IsAtNewBackground`). -/
theorem sum_leftBehindTerm {V V' : TermIndex C → ℂ}
    {w₁ w₂ : Finset (C.pi n ℓ.ord_le).Idx → ℂ} {b b' : (C.pi n ℓ.ord_le).Idx → ℂ}
    (h : (h𝒳.leftBehindValues hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁).IsAtNewBackground
      𝒳 V V' w₁ w₂ b b') :
    ∑ Y, h𝒳.leftBehindTerm hL 𝔫 R s φ 𝒵 E e p T T' D ℓ' 𝔘 𝔓 a₀ 𝔥 w 𝒳₁ Y =
      (∑ i ∈ T.terms ℓ, V i -
        ∑ r ∈ ℓ.relics.attach with r.1.1 = n, V (.relic r.1 (ℓ.relic_scale_le_k r.2))) -
      (∑ i ∈ T'.terms ℓ', V' i -
        ∑ r ∈ ℓ'.relics.attach with r.1.1 = n, V' (.relic r.1 (ℓ'.relic_scale_le_k r.2))) +
        ∑ X ∈ 𝒳, (w₁ X + w₂ X + (ℓ.attachedNumber a₀ 𝔥 𝒳 w e.number X +
          h𝒳.outerWeight hL 𝔫 R s 𝒵 E e p X + h𝒳.stageFactor hL 𝔫 R s 𝒵 p X +
            boxFactor 𝔫 R e p 𝒳₁ X)) + ∑ Δ ∈ ℓ.outerPieces 𝒳, (b Δ - b' Δ) := by
  classical
  have he := h.sum_term h𝒳 (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    disjoint_sdiff_self_right)
  rw [← T.sum_except_topRelics, ← T'.sum_except_topRelics, sum_filter, sum_filter,
    ← T.sum_commonTerms_add_sum_ownTerms T' D ℓ ℓ' (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓,
    ← T'.sum_commonTerms_add_sum_ownTerms T D ℓ' ℓ (C.spacing 0 : ℂ) 𝔫.cubeTest.hG 𝔘 𝔓,
    T'.commonTerms_comm T D ℓ' ℓ]
  simp only [leftBehindValues, sum_filter] at he
  exact he

end AreSmallOld

end Label

end CoreLean.WilsonLoop
