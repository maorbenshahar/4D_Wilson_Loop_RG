module

public import CoreLean.WilsonLoop.Proof.LowerRootDomains
public import CoreLean.WilsonLoop.Proof.LowerScaleReading
public import CoreLean.WilsonLoop.Proof.LowerScaleRest
public import CoreLean.WilsonLoop.Proof.LowerSecondRoot

/-!
# The pairs of the lower scales at the minimiser roots of the runs

Core `prop:lower-scale-chain`, "The smoothness of the pairs", case (a), and the inputs of "The cell
terms" and "The second family", collected in `TermAction.LowerScalePairs`.  Where every term is read
at a minimiser root of `def:evaluation-pairs`(i) of the order `n` of the label, on the sites
`Label.rootSites` of the term, all these inputs are proved here, except for
the holomorphic families of the second family (`TermAction.LowerScalePairs.families`):

* `regular`: `lem:sets-in-spaces`, by `exists_eventually_mem_lowerRegular_minimiserRoot_tubeRadii`;
* `cell` and `coupling` in the layers `i ≥ j + 2`: `lem:base-smooth`, by
  `exists_eventually_baseRead_minimiserRoot_tubeRadii`;
* `cell` and `coupling` in the layers `i ≤ j + 1`: the explicit conditions of the restriction to a
  domain of `𝐃_j`, with (E2) by `exists_eventually_hasLayerGauges_minimiserRoot`;
* `second`: `prop:chain-membership`(iii), by the same restriction.

The remaining input `families` asks for the coordinate families of `lem:trivial-coordinates`(i) in
the derived sets (`cor:sets-second-family`) and for the holomorphic families of the arguments
(`prop:finer-second-order`).

## Main definitions

* `TermArgument.IsRootRead`: an argument whose pair is a minimiser root on a set of sites.
* `Label.rootSites`: the sites at which a term of a lower scale reads a root.

## Main statements

* `TermArgument.IsRootRead.exists_restrict`: the restriction of the root to a domain of `𝐃_j` is a
  pair of the constructions at the scale `j`.
* `Label.Formation.cellRootSites_subset_support`: the cells with a base point in `Λ_j` read their
  root in the support of the label.
* `TermAction.lowerScalePairs_of_isRootRead`: `TermAction.LowerScalePairs` from the properties of
  the roots.
* `exists_eventually_lowerScalePairs_minimiserRoot`: `TermAction.LowerScalePairs` at the roots of
  the runs.
* `ParameterConstants.ChainRunSetting.eventually_isRootRead_background`: the backgrounds of the
  terms are read as roots.

## References

Core `prop:lower-scale-chain`, `def:evaluation-pairs`(i), `prop:chain-membership`(iii),
`lem:sets-in-spaces`, `lem:base-smooth`, `def:lower-cells`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Finset Blocks CubeGrid RetainedSmallField LatticeKappa

open scoped Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section RootRead

variable {C : CubeSystem} {n : ℕ} {Pe : Type*}

/-- **An argument which reads a minimiser root on `X`** (Core `prop:lower-scale-chain`, "The
smoothness of the pairs", case (a); `def:evaluation-pairs`(i)): on a set `Y` in the support of the
label which contains `X`, the pair of the argument is the first representative of an admissible
minimiser root of the order `n` of the label with its current, up to a gauge transformation with
values in `G`, and it satisfies the explicit conditions of `def:evaluation-pairs` over the transform
of the base of the root. -/
def TermArgument.IsRootRead (𝓐 : ConstructionNumbers C G) (Pp : PairSpaceParams N C G)
    (ℓ : Label C n) (X : Finset (Site C.size)) (A : TermArgument N C.size Pe) : Prop :=
  ∃ Y, X ⊆ Y ∧ Y ⊆ ℓ.support ∧
    ∃ U : SupportField G Y,
      HasExplicitConditions Pp ℓ.Ω (𝓐.radii.plusBounds Pp.β n) n (A.pairOn Y) U ∧
      ∃ (R : ℕ) (_ : NeZero R) (d : MinimiserRoot 𝓐 R), d.IsAdmissible ℓ n Y ∧
        (A.pairOn Y, U) ∈ currentOrbit (C := C) 𝓐.boundary.hG Y d.firstRepresentative
          (SupportField.restrict Y d.U)

/-- **The sites about the cube `Q_*(□)` of a cell at which a root is read** (Core
`prop:lower-scale-chain`): those within the side of a cube of `π_j`, for the restriction to a domain
of `𝐃_j`, and within the distance `2 a_{i-1}`, `i` the layer of the cell, for `lem:base-smooth`. -/
def Label.cellRootSites (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k) (q : (C.pi j hj).Idx) :
    Finset (Site C.size) :=
  siteNbhd (ℓ.lowerCellCube hj q) (max (C.pi j hj).side (2 * C.L ^ (ℓ.cellLayer hj q - 1)))

/-- **The sites at which a term of a lower scale reads a root** (Core `def:lower-cells`,
`prop:lower-scale-chain`): those of `Label.cellRootSites` for the term of a cell and for a term of
the coupling, with the cell of its base point, and the domain of a term of the second family.  The
other terms do not enter `TermAction.LowerScalePairs`. -/
def Label.rootSites (ℓ : Label C n) : TermIndex C → Finset (Site C.size)
  | .cell _ hj q => ℓ.cellRootSites hj q
  | .second j hj _ X => (C.pi j hj).unionSites X
  | .coupling j hj z => ℓ.cellRootSites hj (C.pointCube j hj (C.pi j hj) z)
  | _ => ∅

variable {𝓐 : ConstructionNumbers C G} {Pp : PairSpaceParams N C G} {ℓ : Label C n}
  {X X' : Finset (Site C.size)} {A : TermArgument N C.size Pe}

omit [CompactSpace G.carrier] in
/-- The data of `lem:base-smooth` on a set are data on its subsets (Core
`prop:lower-scale-chain`). -/
def TermArgument.BaseRead.mono {hG : G.LieInput} {Q Q' : Finset (Site C.size)} {j i : ℕ}
    {β t β' : ℝ} (h : A.BaseRead (C := C) hG Q j i β t β') (hQ : Q' ⊆ Q) :
    A.BaseRead (C := C) hG Q' j i β t β' :=
  { h with contains := hQ.trans h.contains }

/-- A root on a set is a root on its subsets. -/
theorem TermArgument.IsRootRead.mono (h : A.IsRootRead 𝓐 Pp ℓ X) (hX : X' ⊆ X) :
    A.IsRootRead 𝓐 Pp ℓ X' := by
  obtain ⟨Y, hXY, h⟩ := h
  exact ⟨Y, hX.trans hXY, h⟩

/-- An admissible root of an order is admissible at every smaller order (Core
`def:evaluation-pairs`(i)). -/
theorem MinimiserRoot.IsAdmissible.mono_order {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {j m : ℕ}
    (h : d.IsAdmissible ℓ m X) (hj : j ≤ m) : d.IsAdmissible ℓ j X :=
  { h with
    layers := fun x hx ↦ (min_le_min_right _ hj).trans (h.layers x hx)
    domains := fun hu l hl ↦ (inter_subset_inter Subset.rfl (siteNbhd_mono Subset.rfl
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hj)))).trans
        (h.domains hu l (hl.trans hj))
    weighted := fun x hx ↦ ⟨(h.weighted x hx).1, fun i hi ↦
      (h.weighted x hx).2 i (hi.trans (min_le_min_right _ hj))⟩
    β_mono := h.β_mono.mono (Set.Iic_subset_Iic.2 hj)
    β_le := fun i hi ↦ h.β_le i (hi.trans hj) }

/-- **The restriction of a root to a domain of a finer scale** (Core `prop:chain-membership`(iii),
`prop:membership-step`): on a domain `X₁ ∈ 𝐃_j`, `j < n`, in `X`, the pair of
a root on `X` is a pair of the constructions over the transform of the base of the root,
if this base has the gauges of (E2) on `X₁`. -/
theorem TermArgument.IsRootRead.exists_restrict [ConnectedSpace G.carrier] {j : ℕ} {Cα c : ℝ}
    (h : A.IsRootRead 𝓐 Pp ℓ X) (hR : (𝓐.radii.toStepRadii Pp.β Cα c).IsValid N C.L)
    (hL : 28 ≤ C.L) (hj : j ≤ C.k) (hjn : j < n) {X₁ : Finset (Site C.size)}
    (hD : X₁ ∈ C.domainSites j) (hX₁ : X₁ ⊆ X)
    (hE : ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {Y : Finset (Site C.size)},
      d.IsAdmissible ℓ n Y → X₁ ⊆ Y → X₁ ⊆ ℓ.support → ∀ u : Site C.size → G.carrier,
        HasLayerGauges C G Pp.Br ℓ.Ω j X₁ (𝓐.radii.scaledBounds Pp.β j).box
          (d.U.gauge u).toConfig) :
    ∃ (R : ℕ) (_ : NeZero R) (d : MinimiserRoot 𝓐 R) (U : SupportField G X₁)
      (u : Site C.size → G.carrier),
      d.IsAdmissible ℓ n X₁ ∧
      IsConstructionPair Pp C.domainSites 𝓐.radii 𝓐.classes ⊤ .minimiser ℓ.Ω j X₁
        (A.pairOn X₁) U 0 ∧
      (∀ e ∈ bondsIn X₁, U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2) ∧
      A.pairOn X₁ ∈ scaledConstructionPairs Pp C.domainSites 𝓐.radii 𝓐.classes ℓ.Ω j X₁ := by
  obtain ⟨Y, hXY, hYs, U, hU, R, hR₀, d, hd, u, hu⟩ := h
  have h₁ := hX₁.trans hXY
  have hUu (e) (he : e ∈ bondsIn X₁) : U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2 := by
    rw [SupportField.extend_of_mem _ _ (bondsIn_mono h₁ he)]
    exact congrFun (congrArg Prod.snd hu) ⟨_, bondsIn_mono h₁ he⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hE' : HasLayerGauges C G Pp.Br ℓ.Ω j X₁ (𝓐.radii.scaledBounds Pp.β j).box
      ((SupportField.restrict X₁ (U.extend 1)).extend 1).toConfig := by
    refine (hE hd h₁ (h₁.trans hYs) u).congr fun e he ↦ ?_
    refine Eq.trans ?_
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ (U.extend 1) 1 e he).symm
    exact (congrArg Subtype.val (hUu e he)).symm
  have hs := hU.stepRestrict hR (GaugeGroup.carrier_le_complexified G) hL h₁ ℓ.ord_le
    (Nat.lt_succ_iff.1 hjn) ℓ.isStepSeparated ℓ.Ω_zero (fun _ _ ↦ Subset.rfl) hE'
  have hU₁ (e) (he : e ∈ bondsIn X₁) :
      (SupportField.restrict X₁ (U.extend 1)).extend 1 e.1 e.2 = d.U.gauge u e.1 e.2 := by
    rw [SupportField.extend_of_mem _ _ he]
    exact hUu e he
  have hp : IsConstructionPair Pp C.domainSites 𝓐.radii 𝓐.classes ⊤ .minimiser ℓ.Ω j X₁
      (A.pairOn X₁) (SupportField.restrict X₁ (U.extend 1)) 0 := by
    refine .minimiser hD hj ⟨_, ℓ, R, hR₀, d, rfl, (hd.restrict h₁).mono_order hjn.le, u, ?_⟩
      hs.plusBounds_of_scaledBounds
    refine Prod.ext ?_ (funext fun e ↦ hUu e.1 e.2)
    have h₂ : A.pairOn Y = _ := congrArg Prod.fst hu
    have h₃ : A.pairOn X₁ = (A.pairOn Y).restrict h₁ := rfl
    rw [h₃, h₂]
    rfl
  exact ⟨R, hR₀, d, _, u, hd.restrict h₁, hp, hU₁, _, _, _, _, hp, hs, fun h ↦ by
    rcases h with h | h <;> cases h⟩

/-- The cubes of `π_j` which meet a ball about a site lie within the side of such a cube
of the ball. -/
theorem unionSites_ballCubes_subset_siteNbhd {j : ℕ} (hj : j ≤ C.k) (x : Site C.size)
    (ρ : ℕ) : (C.pi j hj).unionSites ((C.pi j hj).ballCubes x ρ) ⊆
      siteNbhd (siteBox x ρ) (C.pi j hj).side := fun y hy ↦ by
  obtain ⟨z, hz, hzy⟩ := mem_ballCubes_iff_exists_site.1 (mem_unionSites.1 hy)
  exact mem_siteNbhd.2 ⟨z, mem_siteBox.2 hz, (dinf_le_side_sub_one hzy.symm).trans
    (Nat.sub_le _ _)⟩

/-- **A cell with a base point in `Λ_j` reads its root in the support of the label** (Core
`def:lower-cells`, `prop:lower-scale-chain`): in the layers `i ≥ j + 2` by the separation of
`def:label`(ii), and in the others since the sites within the distance `21 M a_j` of `Λ_j` lie in
`Ω_j`.  So the sites `Label.rootSites` of the terms which are not empty lie in the support. -/
theorem Label.Formation.cellRootSites_subset_support (f : ℓ.Formation) (hR : ∀ j ≤ n, 24 ≤ C.R j)
    (hM : 2 ≤ C.M) {j : ℕ} {hj : j ≤ C.k} (hj₁ : 1 ≤ j) (hjn : j ≤ n) {q : (C.pi j hj).Idx}
    {x : Site C.size} (hx : x ∈ (C.pi j hj).sites q) (hxΛ : x ∈ ℓ.Λ j) :
    ℓ.cellRootSites hj q ⊆ ℓ.support := fun y hy ↦ by
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  have hz := mem_siteBox.1 hz
  have h₁ := dinf_triangle y z ((C.pi j hj).centre q)
  have hΩ {l : ℕ} (hl : 1 ≤ l) (h : y ∈ ℓ.Ω l) : y ∈ ℓ.support :=
    ℓ.Ω_one_subset_support (hj₁.trans hjn) (antitone_nat_of_succ_le ℓ.Ω_succ_subset hl h)
  by_cases hi : j + 2 ≤ ℓ.cellLayer hj q
  · have hin : ℓ.cellLayer hj q ≤ n := ℓ.topLayer_le _
    have hc : (C.pi j hj).centre q ∈ ℓ.Ω (ℓ.cellLayer hj q - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact centre_mem_Ω_cellLayer
    refine hΩ (l := ℓ.cellLayer hj q - 1) (by omega)
      ((ℓ.sep (ℓ.cellLayer hj q - 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _) hc ?_)
    have h₂ := hz.trans (Label.cellReach_mul_side_le hi)
    have h₃ : (C.pi j hj).side ≤ C.M * C.L ^ (ℓ.cellLayer hj q - 1) := by
      rw [CubeSystem.pi_side]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by omega))
    have h₄ := Nat.mul_le_mul_right (C.L ^ (ℓ.cellLayer hj q - 1)) hM
    rw [mul_assoc] at h₂ ⊢
    omega
  · refine hΩ hj₁ (f.mem_Ω_of_dinf_le hR hjn hxΛ ?_)
    have h₂ : 2 * C.L ^ (ℓ.cellLayer hj q - 1) ≤ C.M * C.L ^ j :=
      Nat.mul_le_mul hM (Nat.pow_le_pow_right C.L_pos (by omega))
    have h₃ := (dinf_le_side_sub_one ((mem_sites.1 hx).trans
      (mem_sites.1 ((C.pi j hj).centre_mem_sites q)).symm)).trans (Nat.sub_le _ _)
    have h₄ := dinf_triangle x ((C.pi j hj).centre q) y
    rw [dinf_comm ((C.pi j hj).centre q) y] at h₄
    rw [cellReach, ite_eq_right hi] at hz
    rw [CubeSystem.pi_side] at hz hyz h₃
    omega

/-- The set of a term of the coupling lies in the cube `Q_*(□)` of the cell `□` of its base point
(Core `def:lower-cells`(i), `prop:lower-scale-chain`). -/
theorem Label.unionSites_couplingDomain_subset {j : ℕ} (hj : j ≤ C.k) (z : (C.cells j hj).Idx) :
    (C.pi j hj).unionSites (C.couplingDomain hj z) ⊆
      ℓ.lowerCellCube hj (C.pointCube j hj (C.pi j hj) z) := fun x hx ↦ by
  obtain ⟨c, hc, hcx⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hx)
  rw [mem_singleton.1 hc] at hcx
  refine mem_siteBox.2 ((dinf_centre_le (r := 1) (dinf_le_iff.1 (Cubes.Near.symm hcx))).trans ?_)
  have : 2 * (C.pi j hj).side ≤ (ℓ.cellReach hj (C.pointCube j hj (C.pi j hj) z) + 2) *
      (C.pi j hj).side := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The set of a term of the coupling is a domain of `𝐃_j` (Core `def:term-pieces`). -/
theorem CubeSystem.unionSites_couplingDomain_mem_domainSites {j : ℕ} (hj : j ≤ C.k)
    (z : (C.cells j hj).Idx) :
    (C.pi j hj).unionSites (C.couplingDomain hj z) ∈ C.domainSites j :=
  (C.unionSites_mem_domainSites hj).2 (Cubes.isConn_singleton _).isTouchConn.isConn_enlarge

/-- **The pairs of the lower scales at arguments which read minimiser roots** (Core
`prop:lower-scale-chain`, "The smoothness of the pairs", case (a), "The cell terms", "The second
family"): `TermAction.LowerScalePairs` for arguments which read the roots of the numbers `𝓐` on the
sites `Label.rootSites` of the terms, from the properties of the admissible roots of the order `n`
of the label: the gauges of (E2), the spaces of the regular terms (`lem:sets-in-spaces`), the data
of `lem:base-smooth` on the deep cells, and the families of the second family. -/
theorem TermAction.lowerScalePairs_of_isRootRead [ConnectedSpace G.carrier] {Cα c α₀ α₁ t β' : ℝ}
    (hL : 28 ≤ C.L) (hR : (𝓐.radii.toStepRadii Pp.β Cα c).IsValid N C.L) (T : TermAction N C Pe)
    (Δ : (C.pi n ℓ.ord_le).Idx) {𝒜 : TermIndex C → Set (TermArgument N C.size Pe)}
    (h𝒜 : ∀ k, ∀ A ∈ 𝒜 k, A.IsRootRead 𝓐 Pp ℓ (ℓ.rootSites k))
    (hE : ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {Y : Finset (Site C.size)},
      d.IsAdmissible ℓ n Y → ∀ {j : ℕ}, j ≤ C.k → j < n → ∀ {X : Finset (Site C.size)}, X ⊆ Y →
        X ⊆ ℓ.support → ∀ u : Site C.size → G.carrier,
          HasLayerGauges C G Pp.Br ℓ.Ω j X (𝓐.radii.scaledBounds Pp.β j).box
            (d.U.gauge u).toConfig)
    (hreg : ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {Y : Finset (Site C.size)},
      d.IsAdmissible ℓ n Y → ∀ {j : ℕ} (hj : j ≤ C.k) (q : (C.pi j hj).Idx), 1 ≤ j → j < n →
        ℓ.lowerCellCube hj q ⊆ Y → ∀ {A : TermArgument N C.size Pe} {U : SupportField G Y},
        IsConstructionPair Pp C.domainSites 𝓐.radii 𝓐.classes ⊤ .minimiser ℓ.Ω j Y
          (A.pairOn Y) U 0 →
        ∀ u : Site C.size → G.carrier,
          (∀ e ∈ bondsIn (ℓ.lowerCellCube hj q ∩ ℓ.Λ j),
            U.extend 1 e.1 e.2 = d.U.gauge u e.1 e.2) →
          A.pairOn _ ∈ pairSpace Pp j (T.termSites ℓ (.cell j hj q) ∩ ℓ.Λ j) α₀ α₁ α₀)
    (hbase : ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot 𝓐 R} {Y : Finset (Site C.size)},
      d.IsAdmissible ℓ n Y → ∀ {j : ℕ} {hj : j ≤ C.k} {q : (C.pi j hj).Idx},
        j + 2 ≤ ℓ.cellLayer hj q →
        siteNbhd (ℓ.lowerCellCube hj q) (2 * C.L ^ (ℓ.cellLayer hj q - 1)) ⊆ Y →
        ∀ (u : Site C.size → G.carrier) {A : TermArgument N C.size Pe},
          (A.pairOn (ℓ.lowerCellCube hj q)).EqOnInterior
            ((PairOn.ofCurrent (C.spacing 0) 𝓐.boundary.hG (ℓ.lowerCellCube hj q)
              d.firstRepresentative).gauge fun x ↦ u x) →
          Nonempty (A.BaseRead (C := C) Pp.setting.hG (ℓ.lowerCellCube hj q) j
            (ℓ.cellLayer hj q) Pp.βd t β'))
    {S : DensitySpaces N C} {cδ : ℝ}
    (hfam : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
      ∀ z ∈ (C.cells j hj).pointsIn (layerOf ℓ.Ω n ((C.pi n ℓ.ord_le).sites Δ) i),
        (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.baseDomains hj z,
          ∃ s ∈ Set.Ioc (0 : ℝ) 1, C.finerDiameter X ≤ cδ * (C.L : ℝ) ^ (i - j) →
            S.MixedSecondFineFamilies Pp.setting.hG
              (C.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)
              i Pp.βd ((C.L : ℝ) ^ (i - j))⁻¹ s (finerWeight N C.L 𝓐.radii.CJ (𝓐.radii.ρ₂ j))
              (𝒜 (.second j hj z X))) :
    T.LowerScalePairs ℓ Pp.setting.hG 𝒜 Δ Pp S 𝓐.radii 𝓐.classes α₀ α₁ t β' cδ := by
  -- the restriction to the domain of the scale `j` about the cube of a cell
  have hcell {j : ℕ} (hj : j ≤ C.k) (hjn : j < n) (q : (C.pi j hj).Idx)
      {A : TermArgument N C.size Pe} (h : A.IsRootRead 𝓐 Pp ℓ (ℓ.cellRootSites hj q)) :=
    h.exists_restrict hR hL hj hjn
      (X₁ := (C.pi j hj).unionSites ((C.pi j hj).ballCubes ((C.pi j hj).centre q)
        ((ℓ.cellReach hj q + 2) * (C.pi j hj).side)))
      ((C.unionSites_mem_domainSites hj).2 isConn_ballCubes)
      ((unionSites_ballCubes_subset_siteNbhd hj _ _).trans
        (siteNbhd_mono Subset.rfl (le_max_left _ _))) fun hd hY hs u ↦ hE hd hj hjn hY hs u
  -- the data of `lem:base-smooth` on the cube of a deep cell
  have hdeep {j : ℕ} {hj : j ≤ C.k} {q : (C.pi j hj).Idx} {A : TermArgument N C.size Pe}
      (h : A.IsRootRead 𝓐 Pp ℓ (ℓ.cellRootSites hj q)) (hi : j + 2 ≤ ℓ.cellLayer hj q) :
      Nonempty (A.BaseRead (C := C) Pp.setting.hG (ℓ.lowerCellCube hj q) j (ℓ.cellLayer hj q)
        Pp.βd t β') := by
    obtain ⟨Y, hXY, -, U, -, R, _, d, hd, u, hu⟩ := h
    have hQY := (subset_siteNbhd (ℓ.lowerCellCube hj q) _).trans hXY
    refine hbase hd hi ((siteNbhd_mono Subset.rfl (le_max_right _ _)).trans hXY) u ?_
    have h₁ : A.pairOn (ℓ.lowerCellCube hj q) = (A.pairOn Y).restrict hQY := rfl
    have h₂ : A.pairOn Y = _ := congrArg Prod.fst hu
    rw [h₁, h₂]
    exact .refl _
  constructor
  · intro j hj hj₁ hjn q _ A hA
    obtain ⟨R, _, d, U, u, hd, hp, hU, -⟩ := hcell hj hjn q (h𝒜 (.cell j hj q) A hA)
    have hQ : ℓ.lowerCellCube hj q ⊆ _ := siteBox_subset_unionSites_ballCubes (g := C.pi j hj)
      (x := (C.pi j hj).centre q) (ρ := (ℓ.cellReach hj q + 2) * (C.pi j hj).side)
    exact hreg hd hj q hj₁ hjn hQ hp u
      fun e he ↦ hU e (bondsIn_mono (inter_subset_left.trans hQ) he)
  · intro j hj hj₁ hjn q _ A hA
    split_ifs with hi
    · exact hdeep (h𝒜 (.cell j hj q) A hA) hi
    · obtain ⟨R, _, d, U, u, hd, hp, hU, -⟩ := hcell hj hjn q (h𝒜 (.cell j hj q) A hA)
      exact hp.mem_lowerLayer siteBox_subset_unionSites_ballCubes
  · intro j hj hj₁ hjn z _ _ X hX A hA
    obtain ⟨-, -, -, -, -, -, -, -, h⟩ := (h𝒜 (.second j hj z X) A hA).exists_restrict hR hL hj hjn
      ((C.unionSites_mem_domainSites hj).2 (Cubes.mem_domains.1 (mem_filter.1 hX).1))
      Subset.rfl fun hd hY hs u ↦ hE hd hj hjn hY hs u
    exact h
  · exact hfam
  · intro j hj hj₁ hjn i hin z hz A hA
    split_ifs with hi
    · have hsc : ℓ.toDomainSeq.toDomSeq.sc ((C.cells j hj).centre z) = i := by
        have h := mem_pointsIn.1 hz
        rw [ℓ.layerOf_eq hin] at h
        exact (ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.1 (mem_inter.1 h).2).symm
      have hq : ℓ.cellLayer hj (C.pointCube j hj (C.pi j hj) z) = i :=
        (Label.cellLayer_pointCube (ℓ.le_sc_iff.1 (hsc ▸ by omega))).trans hsc
      have hi' : j + 2 ≤ ℓ.cellLayer hj (C.pointCube j hj (C.pi j hj) z) := hi.trans_eq hq.symm
      obtain ⟨h⟩ := hdeep (h𝒜 (.coupling j hj z) A hA) hi'
      rw [hq] at h
      exact Or.inl ⟨h.mono (Label.unionSites_couplingDomain_subset hj z)⟩
    · obtain ⟨R, _, d, U, u, hd, hp, -, -⟩ := (h𝒜 (.coupling j hj z) A hA).exists_restrict hR hL hj
        hjn        (CubeSystem.unionSites_couplingDomain_mem_domainSites hj z)
        ((Label.unionSites_couplingDomain_subset hj z).trans (subset_siteNbhd _ _))
        fun hd hY hs u ↦ hE hd hj hjn hY hs u
      exact hp.mem_lowerLayer Subset.rfl

end RootRead

/-- **The pairs of the lower scales at the minimiser roots of the runs** (Core
`prop:lower-scale-chain`, "The smoothness of the pairs", case (a), "The cell terms", "The second
family"): for a block size which is not too small, the numbers of `thm:background-field` with its
decay, all radii `0 < α₀ ≤ a`, `α₁ > 0` of the spaces, every `β' ≤ β_d < 1` and `t > 0`, uniformly
for small `γ`, the arguments which read the minimiser roots of the run on the sites
`Label.rootSites` of the terms (`TermArgument.IsRootRead`) satisfy `TermAction.LowerScalePairs` with
the bound `t`.  For a cell with a base point in `Λ_j` these sites lie in the support of the label
(`Label.Formation.cellRootSites_subset_support`).  The one input is the last one, the holomorphic
families of the second family (`TermAction.LowerScalePairs.families`: `cor:sets-second-family`,
`prop:finer-second-order`). -/
theorem exists_eventually_lowerScalePairs_minimiserRoot [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] (hL : 28 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) :
    ∃ (m₀ : ℕ) (a : ℝ), 0 < a ∧ ∀ (C : PreCouplingConstants L), m₀ ≤ C.m →
      C.toConstructionExponents.IsStageZero → ∀ (P : ZeroCouplingSetting G L) (eMc : ℕ)
      (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds),
      HasSupportMovedMinimiser P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ →
      HasSupportFieldDecay P.K P.isLogRadius G.lieInput_of_compactSpace b.Kd C₀ →
      summationR1 L (1 / 2) (b.Kd.δ₂ / 2) ≤ ((L ^ eMc : ℕ) : ℝ) →
      ∀ {α₀ α₁ : ℝ}, 0 < α₀ → α₀ ≤ a → 0 < α₁ → ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t →
      ∀ {f CJ cE : ℝ} (hf : 1 ≤ f) (hJ : 1 ≤ CJ) (hc : 0 < cE),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (Pp : PairSpaceParams N Z.setting.cubeSystem G), Pp.setting.consts.SameNumbers P₀ →
        Pp.βd = βd →
      ∀ {Cα c : ℝ}, ((Z.setting.backgroundRadii hf hJ hc).toStepRadii Pp.β Cα c).IsValid N L →
      ∀ {n : ℕ} (ℓ : Label Z.setting.cubeSystem n) {Pe : Type*}
        (T : TermAction N Z.setting.cubeSystem Pe)
        (Δ : (Z.setting.cubeSystem.pi n ℓ.ord_le).Idx)
        (𝒜 : TermIndex Z.setting.cubeSystem → Set (TermArgument N Z.setting.cubeSystem.size Pe)),
        (∀ k, ∀ A ∈ 𝒜 k, A.IsRootRead
          (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b) Pp ℓ (ℓ.rootSites k)) →
      ∀ {β' : ℝ}, β' ∈ Set.Ioc 0 βd →
      ∀ (S : DensitySpaces N Z.setting.cubeSystem) (cδ : ℝ),
        (∀ j (hj : j ≤ Z.setting.cubeSystem.k), 1 ≤ j → ∀ hjn : j < n, ∀ i ≤ n, j + 2 ≤ i →
          ∀ z ∈ (Z.setting.cubeSystem.cells j hj).pointsIn
              (layerOf ℓ.Ω n ((Z.setting.cubeSystem.pi n ℓ.ord_le).sites Δ) i),
            (Z.setting.cubeSystem.cells j hj).centre z ∈ ℓ.innerΛ j hj →
            ∀ X ∈ ℓ.baseDomains hj z, ∃ s ∈ Set.Ioc (0 : ℝ) 1,
              Z.setting.cubeSystem.finerDiameter X ≤
                cδ * (Z.setting.cubeSystem.L : ℝ) ^ (i - j) →
              S.MixedSecondFineFamilies Pp.setting.hG
                (Z.setting.cubeSystem.unionSites_subset_trivialBox (le_trans hjn ℓ.ord_le) X)
                i Pp.βd ((Z.setting.cubeSystem.L : ℝ) ^ (i - j))⁻¹ s
                (finerWeight N Z.setting.cubeSystem.L CJ
                  ((Z.setting.backgroundRadii hf hJ hc).ρ₂ j)) (𝒜 (.second j hj z X))) →
        T.LowerScalePairs ℓ Pp.setting.hG 𝒜 Δ Pp S (Z.setting.backgroundRadii hf hJ hc)
          (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b).classes α₀ α₁ t β' cδ := by
  obtain ⟨m₁, H₁⟩ := exists_eventually_baseRead_minimiserRoot_tubeRadii (G := G)
    (hL.trans' (by norm_num))
  obtain ⟨m₂, a, ha, H₂⟩ := exists_eventually_mem_lowerRegular_minimiserRoot_tubeRadii (G := G)
    (hL.trans' (by norm_num)) hP₀
  obtain ⟨m₃, H₃⟩ := exists_eventually_hasLayerGauges_minimiserRoot (G := G)
    (hL.trans' (by norm_num))
  refine ⟨max m₁ (max m₂ m₃), a, ha, ?_⟩
  intro C hm₀ hC P eMc O Hc b hb C₀ hC₀ hdec hr1 α₀ α₁ hα₀ hα₀a hα₁ βd hβd t ht f CJ cE hf hJ hc
  obtain ⟨hm₁, hm₂, hm₃⟩ : m₁ ≤ C.m ∧ m₂ ≤ C.m ∧ m₃ ≤ C.m := by omega
  filter_upwards [H₁ C hm₁ P eMc O Hc b hb hC₀ hdec hr1 hβd ht,
    H₂ C hm₂ P eMc O Hc b hα₀ hα₀a hα₁, H₃ C hm₃ hC P eMc O Hc b hf hJ hc] with γ H₁ H₂ H₃
  intro hγ Z Pp hPp hPβ Cα c hR n ℓ Pe T Δ 𝒜 h𝒜 β' hβ' S cδ hfam
  subst hPβ
  exact T.lowerScalePairs_of_isRootRead (C := Z.setting.cubeSystem) hL hR Δ h𝒜
    (fun hd _ hj hjn _ hY hs u ↦ H₃ hγ Z Pp _ hd hjn.le hj (fun _ _ ↦ Subset.rfl) hY hs u)
    (fun hd _ hj q hj₁ hjn hQ _ _ hp u hU ↦
      H₂ hγ Z hf hJ hc Pp hPp hd hj q hj₁ hjn.le hjn.le hQ T hp u hU)
    (fun hd _ _ _ hi hY u _ hA ↦ H₁ hγ Z hf hJ hc hd hi (ℓ.topLayer_le _) hY u hA β' hβ') hfam

/-! ### The backgrounds of the terms -/

/-- The conditions of `def:evaluation-pairs`(i) on a root depend on the domains of the label only,
for a label of a positive order. -/
theorem MinimiserRoot.IsAdmissible.of_Ω_eq {C : CubeSystem} {𝓐 : ConstructionNumbers C G} {R : ℕ}
    [NeZero R] {d : MinimiserRoot 𝓐 R} {n n' j : ℕ} {ℓ' : Label C n'} {ℓ : Label C n}
    {X : Finset (Site C.size)} (h : d.IsAdmissible ℓ' j X) (hΩ : ℓ'.Ω = ℓ.Ω) (hn : 1 ≤ n) :
    d.IsAdmissible ℓ j X := by
  have hs : ℓ.support ⊆ ℓ'.support := by
    rcases Nat.eq_zero_or_pos n' with hn' | hn'
    · rw [ℓ'.support_of_ord_eq_zero hn']
      exact subset_univ _
    · rw [ℓ.support_of_one_le hn, ℓ'.support_of_one_le hn', hΩ]
  have hX : X ∩ ℓ.support ⊆ X ∩ ℓ'.support := inter_subset_inter_left hs
  exact
    { h with
      layers := fun x hx ↦ (min_le_min_left j (ℓ'.le_sc_iff.2 (by
        rw [hΩ]; exact ℓ.le_sc_iff.1 le_rfl))).trans (h.layers x hx)
      reading := fun hu ↦ (siteNbhd_mono hX le_rfl).trans (h.reading hu)
      domains := fun hu l hl ↦ (inter_subset_inter (hΩ ▸ Subset.rfl)
        (siteNbhd_mono hX le_rfl)).trans (h.domains hu l hl) }

/-- **The backgrounds of the terms are read as minimiser roots** (Core `prop:lower-scale-chain`, the
pairs `(U_n, J(U_n))`; `prop:chain-membership`(i)): uniformly for small `γ`, an argument whose pair
on the part of a domain `Y ∈ 𝐃_{n+1}` in the support of the label of a term of the order `n + 1` is
the background of the term with its current, or their transform by a gauge transformation with
values in `G`, reads a minimiser root on every subset of this part.  The
explicit conditions of the background at the order `n + 1` use `lem:layer-gauge-condition` by name.
-/
theorem ParameterConstants.ChainRunSetting.eventually_isRootRead_background {L : ℕ}
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (b : ConstructionBounds) {f CJ cE : ℝ} (hf : 1 ≤ f)
    (hJ : 1 ≤ CJ) (hc : 0 < cE) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
      (Q : PairSpaceParams N Z.setting.cubeSystem G), Q.β ≤ 1 / 4 →
      P.K.LayerGaugeCondition Q b.Kd eMc →
      ∀ (n : ℕ) (hn : n < Z.k), ∀ t ∈ Set.range (Z.density (n + 1) hn).term ∪
        Set.range (Z.setting.historyFresh Z.runData Z.run.β Z.run.x hn).term,
      ∀ y ∈ t.history, t.testFunction Z.runData.c y ≠ 0 →
      ∀ Y ∈ Z.setting.cubeSystem.domainSites (n + 1),
      ∀ (u : Site Z.setting.cubeSystem.size → G.carrier) {Pe : Type*}
        {A : TermArgument N Z.setting.cubeSystem.size Pe},
        A.pairOn (Y ∩ t.label.support) = (PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG _
          (t.backgroundConfig y)).gauge (fun x ↦ u x) →
      ∀ {X : Finset (Site Z.setting.cubeSystem.size)}, X ⊆ Y ∩ t.label.support →
        A.IsRootRead (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b) Q t.label
          X := by
  filter_upwards [eventually_background_mem_minimisers C P eMc O Hc b,
    eventually_isConstructionPair_background C hC P eMc O Hc hf hJ hc b.Kd] with γ hroot hpair
  intro hγ Z Q hβ hG n hn t ht y hy hχ Y hY u Pe A hA X hX
  have hm := hroot hγ Z n hn t ht y hy hχ (Z.setting.backgroundRadii hf hJ hc) (n + 1) _
    (inter_subset_right (s₁ := Y) (s₂ := t.label.support))
  have he := (hpair hγ Z Q hβ hG n hn t ht y hy hχ (n + 1) le_rfl Y hY
    (Z.constructionNumbers (Z.setting.backgroundRadii hf hJ hc) b).classes hm).1
  obtain ⟨n', ℓ', R, hR, d, hℓ, hd, w, hw⟩ := hm
  refine ⟨_, hX, inter_subset_right, (SupportField.restrict _ (t.backgroundField y)).gauge u,
    ?_, R, hR, d,
    hd.of_Ω_eq hℓ n.succ_pos, u * w, ?_⟩
  · rw [hA]
    exact (he.gauge u).hasExplicitConditions
  · refine Prod.ext ?_ ?_
    · have h₁ : PairOn.ofCurrent (Z.scales.spacing 0) Q.setting.hG (Y ∩ t.label.support)
          (t.backgroundConfig y) = _ :=
        congrArg Prod.fst hw
      rw [hA, h₁, PairOn.gauge_gauge]
      rfl
    · have h₂ : SupportField.restrict (Y ∩ t.label.support) (t.backgroundField y) = _ :=
        congrArg Prod.snd hw
      rw [h₂, SupportField.gauge_gauge]

end CoreLean.WilsonLoop

end
