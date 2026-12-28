module

public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.CubeFieldLocality

/-!
# The fields of the chain read the components of their cubes which meet a component of the label

The data of the three fields of a chain vanish at a distance from the components `X` of `𝒳`: they
live on the cubes of `π_n` which meet a set `X^{∼-1}`.  So on a component of the parameter cubes
which avoids these cubes a field vanishes for all parameters, and at the cubes of a set `A` a field
depends on the parameters of those components only which meet both `A` and these cubes.  This is the
step "`s_i(□)` enters only if its component contains a cube of some `J_X` and reaches the domain" of
Core `lem:term-pieces`(ii).

## Main definitions

* `Cubes.AgreeOnReached`: two families of parameters agree on the components of a set of cubes which
  meet both a set `J` and a set `A`.
* `Label.interiorCubes`: the union of the sets `J_X`, the cubes of `π_n` which meet a set `X^{∼-1}`.

## Main statements

* `DomainSeq.paramCubeField_apply_eq_zero_of_component`,
  `DomainSeq.paramCubeSourceField_apply_eq_zero_of_component`: **a field vanishes on a component of
  its cubes on which its data vanish**, whatever the parameters are.
* `DomainSeq.paramCubeField_apply_eq_of_reached`,
  `DomainSeq.paramCubeSourceField_apply_eq_of_reached`: **two fields agree on the cubes of `A` if
  their parameters agree on the components which meet both `A` and the cubes `J` of the data**.
* `Label.AreSmallOld.firstFieldRows_eq_zero_of_notMem`,
  `Label.AreSmallOld.secondFieldRows_eq_zero_of_notMem`, `Label.thirdFieldRows_eq_zero_of_notMem`,
  `Label.AreSmallOld.smoothPairSource_eq_zero_of_notMem`: the data and the source of the fields of
  the chain vanish off `Label.interiorCubes`.

## References

* Core `lem:term-pieces`(ii), `def:chain-fields`, `prop:parameter-field`(iii), (iv), (vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The components which are reached -/

/-- **Two values at a vertex `i` of `A` which are determined by components**: let `v` and `v'` be
values at `i` of functions of two sets `Q` and `Q'` of vertices in `T`, which are `z` if `i` is not
in the set or if a union of components of the set which contains `i` avoids `J`, and which agree if
`i` lies in a common union of components inside the part of `T` which touches both `A` and `J`.  If
`Q` and `Q'` have the same vertices in this part, then `v = v'`. -/
theorem _root_.SimpleGraph.eq_of_touchingPart {α β : Type*} [DecidableEq α] {Γ : SimpleGraph α}
    {T J A Q Q' : Finset α} {v v' z : β} {i : α} (hQ : Q ⊆ T) (hQ' : Q' ⊆ T) (hi : i ∈ A)
    (hQQ : ∀ j ∈ Γ.touchingPart T A ∩ Γ.touchingPart T J, j ∈ Q ↔ j ∈ Q')
    (off : i ∉ Q → v = z) (off' : i ∉ Q' → v' = z)
    (far : ∀ W ⊆ Q, i ∈ W → (∀ a ∈ W, ∀ b ∈ Q, Γ.Adj a b → b ∈ W) → Disjoint W J → v = z)
    (far' : ∀ W ⊆ Q', i ∈ W → (∀ a ∈ W, ∀ b ∈ Q', Γ.Adj a b → b ∈ W) → Disjoint W J → v' = z)
    (near : ∀ W ⊆ Q, W ⊆ Q' → i ∈ W → (∀ a ∈ W, ∀ b ∈ Q, Γ.Adj a b → b ∈ W) →
      (∀ a ∈ W, ∀ b ∈ Q', Γ.Adj a b → b ∈ W) →
      W ⊆ Γ.touchingPart T A ∩ Γ.touchingPart T J → v = v') : v = v' := by
  classical
  by_cases hiT : i ∈ T
  swap
  · exact (off fun h ↦ hiT (hQ h)).trans (off' fun h ↦ hiT (hQ' h)).symm
  set P := (Γ.componentsIn T).part i with hP
  have hiP : i ∈ P := (Γ.componentsIn T).mem_part hiT
  have hcl {q : Finset α} (hq : q ⊆ T) : ∀ a ∈ P ∩ q, ∀ b ∈ q, Γ.Adj a b → b ∈ P ∩ q := by
    intro a ha b hb hab
    obtain ⟨-, -, h⟩ := SimpleGraph.mem_part_componentsIn.1 (mem_inter.1 ha).1
    exact mem_inter.2 ⟨SimpleGraph.mem_part_componentsIn.2 ⟨hiT, hq hb,
      h.trans (hab.reachableIn (hq (mem_inter.1 ha).2) (hq hb))⟩, hb⟩
  by_cases hJ : Disjoint P J
  · have key {q : Finset α} {w : β} (hq : q ⊆ T) (o : i ∉ q → w = z)
        (f : ∀ W ⊆ q, i ∈ W → (∀ a ∈ W, ∀ b ∈ q, Γ.Adj a b → b ∈ W) → Disjoint W J → w = z) :
        w = z := by
      by_cases h : i ∈ q
      · exact f (P ∩ q) inter_subset_right (mem_inter.2 ⟨hiP, h⟩) (hcl hq)
          (hJ.mono_left inter_subset_left)
      · exact o h
    exact (key hQ off far).trans (key hQ' off' far').symm
  have hPT : P ⊆ Γ.touchingPart T A ∩ Γ.touchingPart T J := fun a ha ↦ by
    have hPa : (Γ.componentsIn T).part a = P :=
      (Γ.componentsIn T).part_eq_of_mem ((Γ.componentsIn T).part_mem.2 hiT) ha
    have haT := (Γ.componentsIn T).le ((Γ.componentsIn T).part_mem.2 hiT) ha
    exact mem_inter.2 ⟨SimpleGraph.mem_touchingPart.2 ⟨haT, hPa ▸ not_disjoint_iff.2 ⟨i, hiP, hi⟩⟩,
      SimpleGraph.mem_touchingPart.2 ⟨haT, hPa ▸ hJ⟩⟩
  have hPQ : P ∩ Q = P ∩ Q' := by
    ext a
    simp only [mem_inter]
    exact and_congr_right fun ha ↦ hQQ a (hPT ha)
  by_cases h : i ∈ Q
  · exact near (P ∩ Q) inter_subset_right (hPQ ▸ inter_subset_right) (mem_inter.2 ⟨hiP, h⟩)
      (hcl hQ) (hPQ ▸ hcl hQ') (inter_subset_left.trans hPT)
  · exact (off h).trans (off' fun h' ↦ h ((hQQ i (hPT hiP)).2 h')).symm

/-- **Two families of parameters agree on the components which are reached** (Core
`lem:term-pieces`(ii)): they vanish outside a set `T` of cubes which contains `J`, and agree on the
wall-connected components of `T` which meet both `J` and `A`. -/
def Cubes.AgreeOnReached {m : ℕ} [NeZero m] (J A : Finset (Fin 4 → ZMod m))
    (s s' : (Fin 4 → ZMod m) → ℂ) : Prop :=
  ∃ T, J ⊆ T ∧ (∀ i ∉ T, s i = 0) ∧ (∀ i ∉ T, s' i = 0) ∧
    ∀ i ∈ (wallGraph (ZMod m)).touchingPart T A ∩ (wallGraph (ZMod m)).touchingPart T J, s i = s' i

theorem Cubes.AgreeOnReached.refl {m : ℕ} [NeZero m] (J A : Finset (Fin 4 → ZMod m))
    (s : (Fin 4 → ZMod m) → ℂ) : Cubes.AgreeOnReached J A s s :=
  ⟨univ, subset_univ _, fun i hi ↦ absurd (mem_univ i) hi, fun i hi ↦ absurd (mem_univ i) hi,
    fun _ _ ↦ rfl⟩

namespace DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {A₀ A₀' A B B' J T W Y : Finset (C.pi n hn).Idx} {s s' : (C.pi n hn).Idx → ℂ}
  {F F' : PairFrame N C.size} {𝔧 𝔧' : Form1 N C.size}
  {𝔟 𝔟' : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-! ### Zero data -/

/-- **The function of the data `0` and of the source `0` vanishes** (Core
`prop:parameter-field`(vii)), in every frame in which it is defined. -/
theorem paramCubeSourceField_zero (h : D.IsCubeFieldDefined E A₀ s F B) :
    D.paramCubeSourceField E A₀ s F 0 0 = 0 := by
  have h' := h.isDefinedAt
  have hc := E.pf (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) h'.cells
    (F.toQuad D).U (fun c ↦ D.torusParameters s c) _ h'.lie h'.skew
  rw [Quad.move_zero_eq] at hc
  have h₀ := (hc h'.adm fun c ↦ h'.norm_lt c c.prop).2.2.2.2.2.2.1.1
  have hz : (E.sourceSolution (D.torusRegion A₀)
      (D.torusCubes (CubeSystem.parameterCubes A₀ s)) (D.torusParameters s) (F.toQuad D) 0
      0).val = 0 := by
    rw [ParameterFamilies.sourceSolution, ParameterFamilies.force, map_zero, map_zero]
    exact congrArg Subtype.val h₀
  have hA (k : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      AdF1 k 0 = 0 := by
    funext μ x
    simp [AdF1, Ad]
  have hrow (k : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      ParameterFamilies.gaugeRow k (0 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) = 0 := by
    funext c
    simp [ParameterFamilies.gaugeRow, Ad]
  rw [paramCubeSourceField, ParameterFamilies.framedSourceSolution, hrow,
    show Form1.cast D.size_eq_N0 (0 : Form1 N C.size) = 0 from
      map_zero (Form1.castₗ D.size_eq_N0), hA, hz, hA]
  exact map_zero (Form1.castₗ D.size_eq_N0.symm)

/-- **A field vanishes on a component of its cubes on which its data vanish** (Core
`lem:term-pieces`(ii), `prop:parameter-field`(iv)), for all parameters. -/
theorem paramCubeField_apply_eq_zero_of_component (h : D.IsCubeFieldDefined E A₀ s F B)
    (hκ : 0 < κ) (hWs : W ⊆ CubeSystem.fieldCubes A₀ s)
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (h0 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites W → 𝔟 c = 0)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) {x : Site C.size}
    (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) : D.paramCubeField E A₀ s F 𝔟 μ x = 0 := by
  have hc : 0 ≤ E.c₁₂ := by simpa using (h𝔟.anti (by norm_num : (0 : ℝ) ≤ 16)).le
  exact (paramCubeField_apply_eq_of_component (𝔟' := 0) h h hκ hWs hWs hW hW (fun _ _ ↦ rfl)
    (.refl F) h0 h𝔟 (isSmallCubeData_zero _ _ s zero_le_one hc) hx μ).trans
      (congrFun₂ (paramCubeField_zero _ _ s) μ x)

/-- **A function with a source vanishes on a component of its cubes on which its data and its source
vanish** (Core `lem:term-pieces`(ii), `prop:parameter-field`(iv), (vii)). -/
theorem paramCubeSourceField_apply_eq_zero_of_component (hE : E.HasLocalSources)
    (h : D.IsCubeFieldDefined E A₀ s F B) (hκ : 0 < κ) (hWs : W ⊆ CubeSystem.fieldCubes A₀ s)
    (hW : ∀ i ∈ W, ∀ j ∈ CubeSystem.fieldCubes A₀ s, (wallGraph (ZMod _)).Adj i j → j ∈ W)
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites W, 𝔧 μ x = 0)
    (h0 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites W → 𝔟 c = 0)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) {x : Site C.size}
    (hx : x ∈ (C.pi n hn).unionSites W) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = 0 := by
  have hc : 0 ≤ E.c₁₂ := by simpa using (h𝔟.anti (by norm_num : (0 : ℝ) ≤ 16)).le
  exact (paramCubeSourceField_apply_eq_of_component (𝔧' := 0) (𝔟' := 0) hE h h hκ hWs hWs hW hW
    (fun _ _ ↦ rfl) (.refl F) hj h0 h𝔟 (isSmallCubeSource_zero _ _ s zero_le_one hc) hx μ).trans
      (congrFun₂ (paramCubeSourceField_zero h) μ x)

/-! ### The parameters which are reached -/

/-- The cubes of a field lie in a set which contains the centre and the support of the parameters.
-/
private theorem fieldCubes_subset_of_eq_zero (hA₀ : A₀ ⊆ T) (hs : ∀ i ∉ T, s i = 0) :
    CubeSystem.fieldCubes A₀ s ⊆ T := union_subset hA₀ fun i hi ↦
  by_contra fun h ↦ (CubeSystem.mem_parameterCubes.1 hi).2 (hs i h)

/-- The cubes of a field in a set on which the parameters agree. -/
private theorem mem_fieldCubes_congr {i : (C.pi n hn).Idx} (h : s i = s' i) :
    i ∈ CubeSystem.fieldCubes A₀ s ↔ i ∈ CubeSystem.fieldCubes A₀ s' := by
  simp only [CubeSystem.fieldCubes, mem_union, CubeSystem.mem_parameterCubes]
  rw [h]

/-- **A field reads the components of its cubes which are reached** (Core `lem:term-pieces`(ii)):
let the cubes of two fields with the centre `A₀ ⊆ J` lie in `Y`, let their frames agree on `Y`, and
let their data agree at the cubes of `Y` and vanish at those which are not in `J`.  If the
parameters agree on the components which are reached from `J` and `A`, the fields agree on the cubes
of `A`. -/
theorem paramCubeField_apply_eq_of_reached (h : D.IsCubeFieldDefined E A₀ s F B)
    (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hκ : 0 < κ)
    (hA₀ : A₀ ⊆ J) (hs : Cubes.AgreeOnReached J A s s')
    (hY : CubeSystem.fieldCubes A₀ s ⊆ Y) (hY' : CubeSystem.fieldCubes A₀ s' ⊆ Y)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites Y) F F')
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites Y → 𝔟 c = 𝔟' c)
    (h0 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (Y \ J) → 𝔟 c = 0)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 16 𝔟) (h𝔟' : D.IsSmallCubeData E A₀ s' F' 16 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites A) (μ : Fin 4) :
    D.paramCubeField E A₀ s F 𝔟 μ x = D.paramCubeField E A₀ s' F' 𝔟' μ x := by
  obtain ⟨T, hJT, hT, hT', hs⟩ := hs
  have hmem {W : Finset (C.pi n hn).Idx} :
      (C.pi n hn).cubeOf x ∈ W → x ∈ (C.pi n hn).unionSites W := CubeGrid.mem_unionSites.2
  have hsub {W Q : Finset (C.pi n hn).Idx} (hW : W ⊆ Q) (hQ : Q ⊆ Y) (hd : Disjoint W J) :
      (C.pi n hn).unionSites W ⊆ (C.pi n hn).unionSites (Y \ J) :=
    CubeGrid.unionSites_mono (subset_sdiff.2 ⟨hW.trans hQ, hd⟩)
  refine SimpleGraph.eq_of_touchingPart (z := 0)
    (fieldCubes_subset_of_eq_zero (hA₀.trans hJT) hT)
    (fieldCubes_subset_of_eq_zero (hA₀.trans hJT) hT') (CubeGrid.mem_unionSites.1 hx)
    (fun j hj ↦ mem_fieldCubes_congr (hs j hj))
    (fun hi ↦ paramCubeField_apply_eq_zero (fun h ↦ hi (CubeGrid.mem_unionSites.1 h)) μ)
    (fun hi ↦ paramCubeField_apply_eq_zero (fun h ↦ hi (CubeGrid.mem_unionSites.1 h)) μ)
    (fun W hWQ hiW hW hd ↦ paramCubeField_apply_eq_zero_of_component h hκ hWQ hW
      (fun c hc ↦ h0 c (hsub hWQ hY hd hc)) h𝔟 (hmem hiW) μ)
    (fun W hWQ hiW hW hd ↦ paramCubeField_apply_eq_zero_of_component h' hκ hWQ hW
      (fun c hc ↦ ?_) h𝔟' (hmem hiW) μ)
    (fun W hWQ hWQ' hiW hW hW' hWr ↦ paramCubeField_apply_eq_of_component h h' hκ hWQ hWQ' hW hW'
      (fun i hi ↦ ?_) (hF.mono (CubeGrid.unionSites_mono (hWQ.trans hY)))
      (fun c hc ↦ hbb c (CubeGrid.unionSites_mono (hWQ.trans hY) hc)) h𝔟
      (h𝔟'.anti (by norm_num)) (hmem hiW) μ)
  · have hc' := hsub hWQ hY' hd hc
    rw [← hbb c (CubeGrid.unionSites_mono sdiff_subset hc'), h0 c hc']
  · simp only [Finset.piecewise, hs i (hWr hi)]

/-- **A function with a source reads the components of its cubes which are reached** (Core
`lem:term-pieces`(ii)): as `paramCubeField_apply_eq_of_reached`, for families with local sources and
for sources which agree on `Y` and vanish at the cubes of `Y` which are not in `J`. -/
theorem paramCubeSourceField_apply_eq_of_reached (hE : E.HasLocalSources)
    (h : D.IsCubeFieldDefined E A₀ s F B) (h' : D.IsCubeFieldDefined E A₀ s' F' B') (hκ : 0 < κ)
    (hA₀ : A₀ ⊆ J) (hs : Cubes.AgreeOnReached J A s s')
    (hY : CubeSystem.fieldCubes A₀ s ⊆ Y) (hY' : CubeSystem.fieldCubes A₀ s' ⊆ Y)
    (hF : PairFrame.AgreeOn G ((C.pi n hn).unionSites Y) F F')
    (hj : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites Y, 𝔧 μ x = 𝔧' μ x)
    (hj0 : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (Y \ J), 𝔧 μ x = 0)
    (hbb : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites Y → 𝔟 c = 𝔟' c)
    (h0 : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈
      (C.pi n hn).unionSites (Y \ J) → 𝔟 c = 0)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 16 𝔧 𝔟) (h𝔟' : D.IsSmallCubeSource E A₀ s' F' 16 𝔧' 𝔟')
    {x : Site C.size} (hx : x ∈ (C.pi n hn).unionSites A) (μ : Fin 4) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x = D.paramCubeSourceField E A₀ s' F' 𝔧' 𝔟' μ x := by
  obtain ⟨T, hJT, hT, hT', hs⟩ := hs
  have hmem {W : Finset (C.pi n hn).Idx} :
      (C.pi n hn).cubeOf x ∈ W → x ∈ (C.pi n hn).unionSites W := CubeGrid.mem_unionSites.2
  have hsub {W Q : Finset (C.pi n hn).Idx} (hW : W ⊆ Q) (hQ : Q ⊆ Y) (hd : Disjoint W J) :
      (C.pi n hn).unionSites W ⊆ (C.pi n hn).unionSites (Y \ J) :=
    CubeGrid.unionSites_mono (subset_sdiff.2 ⟨hW.trans hQ, hd⟩)
  have hYJ : (C.pi n hn).unionSites (Y \ J) ⊆ (C.pi n hn).unionSites Y :=
    CubeGrid.unionSites_mono sdiff_subset
  refine SimpleGraph.eq_of_touchingPart (z := 0)
    (fieldCubes_subset_of_eq_zero (hA₀.trans hJT) hT)
    (fieldCubes_subset_of_eq_zero (hA₀.trans hJT) hT') (CubeGrid.mem_unionSites.1 hx)
    (fun j hj ↦ mem_fieldCubes_congr (hs j hj))
    (fun hi ↦ paramCubeSourceField_apply_eq_zero (fun h ↦ hi (CubeGrid.mem_unionSites.1 h)) μ)
    (fun hi ↦ paramCubeSourceField_apply_eq_zero (fun h ↦ hi (CubeGrid.mem_unionSites.1 h)) μ)
    (fun W hWQ hiW hW hd ↦ paramCubeSourceField_apply_eq_zero_of_component hE h hκ hWQ hW
      (fun ν y hy ↦ hj0 ν y (hsub hWQ hY hd hy)) (fun c hc ↦ h0 c (hsub hWQ hY hd hc)) h𝔟
      (hmem hiW) μ)
    (fun W hWQ hiW hW hd ↦ paramCubeSourceField_apply_eq_zero_of_component hE h' hκ hWQ hW
      (fun ν y hy ↦ ?_) (fun c hc ↦ ?_) h𝔟' (hmem hiW) μ)
    (fun W hWQ hWQ' hiW hW hW' hWr ↦ paramCubeSourceField_apply_eq_of_component hE h h' hκ hWQ hWQ'
      hW hW' (fun i hi ↦ ?_) (hF.mono (CubeGrid.unionSites_mono (hWQ.trans hY)))
      (fun ν y hy ↦ hj ν y (CubeGrid.unionSites_mono (hWQ.trans hY) hy))
      (fun c hc ↦ hbb c (CubeGrid.unionSites_mono (hWQ.trans hY) hc)) h𝔟
      (h𝔟'.anti (by norm_num)) (hmem hiW) μ)
  · have hy' := hsub hWQ hY' hd hy
    rw [← hj ν y (hYJ hy'), hj0 ν y hy']
  · have hc' := hsub hWQ hY' hd hc
    rw [← hbb c (hYJ hc'), h0 c hc']
  · simp only [Finset.piecewise, hs i (hWr hi)]

end DomainSeq

/-! ### The cubes of the data of the chain -/

namespace Label

open RetainedGauge SequenceIndex

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} {Y : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ 𝒳) in
/-- **The union of the sets `J_X`** (Core `lem:term-pieces`(ii)): the cubes of `π_n` which meet a
set `X^{∼-1}`, `X ∈ 𝒳`.  They contain the centres of the three fields, and the constraint fields and
the source vanish off them. -/
def interiorCubes : Finset (C.pi n ℓ.ord_le).Idx :=
  𝒳.biUnion fun X ↦ (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior X)

theorem mem_unionSites_interiorCubes {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) :
    x ∈ (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳) :=
  CubeGrid.mem_unionSites.2 <| mem_biUnion.2
    ⟨X, hX, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩⟩

/-- A cube of `J_X` is a cube of `X`. -/
theorem exists_mem_of_mem_interiorCubes {i : (C.pi n ℓ.ord_le).Idx}
    (hi : i ∈ ℓ.interiorCubes 𝒳) : ∃ X ∈ 𝒳, i ∈ X := by
  obtain ⟨X, hX, hiX⟩ := mem_biUnion.1 hi
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hiX
  exact ⟨X, hX, CubeGrid.mem_unionSites.1 (componentInterior_subset X hx)⟩

/-- **The centre of the third field lies in the sets `J_X`** (Core `def:chain-fields`), as those of
the first two (`Label.AreSmallOld.chainFieldCentre_subset`). -/
theorem labelFieldCentre_subset_interiorCubes :
    ℓ.labelFieldCentre 𝒳 Y ⊆ ℓ.interiorCubes 𝒳 := fun i hi ↦ by
  obtain ⟨X, hX, hiX⟩ := mem_biUnion.1 (mem_inter.1 hi).2
  obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hiX
  obtain ⟨x, hx, hyx⟩ := mem_siteNbhd.1 hy
  refine CubeGrid.mem_unionSites.1 (mem_unionSites_interiorCubes hX
    (mem_componentInterior_of_dinf_le hx ?_))
  rw [Blocks.dinf_comm]
  exact hyx.trans (Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
    (pow_pos C.L_pos _))

/-- **A bond with an end in a box starts at a cube of a set `J_X`**, on the layers `i ≤ n`. -/
theorem AreSmallOld.centre_mem_interiorCubes (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    (C.cells i hi).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳) := by
  obtain ⟨y, hy, hd⟩ : ∃ y ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳,
      Blocks.dinf y ((C.cells i hi).centre b.2) ≤ C.L ^ i := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, (Blocks.dinf_comm _ _).trans_le ((C.cells i hi).dinf_centre_add_unit_le _ _)⟩
  obtain ⟨X, hX, hyX⟩ := mem_treatedBoxRegion.1 hy
  refine mem_unionSites_interiorCubes hX (mem_componentInterior_of_dinf_le
    ((h𝒳 X hX).treatedBox_subset_componentInterior_two hyX) (hd.trans ?_))
  exact (Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))

section Rows

variable [CompactSpace G.carrier]

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {𝔟 : BoundaryParams C G}
  {U c₃ : Config N C.size} {W₀ : ComplexData N C.toScales}

/-- **The constraint field of `𝐇₃` vanishes off the sets `J_X`** (Core, after
`def:chain-fields`). -/
theorem firstFieldRows_eq_zero_of_notMem {eW : ℕ} {hw : eW ≤ C.eM}
    {c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom}
    (h : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∉
      (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳)) :
    h𝒳.firstFieldRows hL 𝔫 R s z hw U c = 0 := by
  have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
    (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
    (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
  exact firstFieldRows_eq_zero fun hb ↦ h (h𝒳.centre_mem_interiorCubes c.2.1 hin hb)

omit [CompactSpace G.carrier] in
/-- **The constraint field of `𝐇₂` vanishes off the sets `J_X`** (Core `def:chain-fields`). -/
theorem secondFieldRows_eq_zero_of_notMem {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom}
    (h : (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∉
      (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳)) :
    h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c = 0 := by
  have hin := DomainSeq.le_of_mem_layerBonds (D := outerWalkSeq[h𝒳, hL, 𝔟, hw])
    (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le)
    (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite c)
  unfold secondFieldRows DomainSeq.cutRows
  exact ite_eq_right fun hb ↦
    h (h𝒳.centre_mem_interiorCubes (b := (c.1.2.2, _)) c.2.1 hin (mem_inter.1 hb).1)

omit [CompactSpace G.carrier] in
/-- **The source of `𝐇₁` vanishes off the sets `J_X`** (Core `eq:cut-source`). -/
theorem smoothPairSource_eq_zero_of_notMem [NeZero N] {J : Form1 N C.size} (he : 1 ≤ 𝔟.eMc)
    {x : Site C.size} (hx : x ∉ (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳)) (μ : Fin 4) :
    h𝒳.smoothPairSource 𝔟 hL U J μ x = 0 :=
  h𝒳.pairSource_apply_eq_zero_of_notMem (Y := univ) isChainCut_chainCutoff he (mem_univ _)
    (fun h ↦ hx (CubeGrid.mem_unionSites.2 (labelFieldCentre_subset_interiorCubes h))) μ

end AreSmallOld

omit [CompactSpace G.carrier] in
/-- **The constraint field of `𝐇₁` vanishes off the sets `J_X`** (Core `def:chain-fields`): it is
cut to the bonds in the sets `X^{∼-1}`. -/
theorem thirdFieldRows_eq_zero_of_notMem {eW : ℕ} {hw : eW ≤ C.eM} {V₀ : ComplexData N C.toScales}
    {U₂ : Config N C.size} {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom}
    (h : (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∉
      (C.pi n ℓ.ord_le).unionSites (ℓ.interiorCubes 𝒳)) :
    ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c = 0 :=
  ite_eq_right fun hb ↦ by
    obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 hb
    exact h (mem_unionSites_interiorCubes hX (Scales.mem_bondsWithin.1 hbX).1)

end Rows

end Label

end CoreLean.WilsonLoop

end
