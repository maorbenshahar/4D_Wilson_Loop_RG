module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.SequenceLayers
public import CoreLean.WilsonLoop.Core.SiteGraph
public import CoreLean.WilsonLoop.Core.StepLayerIncrement
public import CoreLean.WilsonLoop.Core.ThirdPairUnitGain
public import CoreLean.WilsonLoop.Core.ThroughConditions

/-!
# The domains and the units of a formation through treated components

## Main definitions

* `ThroughFormation.Level` records the two labels, the treated components and the domains.
* `ThroughFormation.Geometry` puts these data over the finite prefix of a formation.

## Main statements

* `Geometry.nested_layers` iterates the adjacent comparisons in Core `eq:nested-layers`.
* `Geometry.label_subset` compares the sequences at the sites of the later reading domain.
* `Geometry.unitGainOn_le` gives `eq:through-gain` for the actual new units.
* `Geometry.siteNbhd_enlarge_subset` gives the extra collar of the Lean third-pair theorem
  when there is an intervening level. See `Level.not_siteNbhd_enlarge_subset` for the
  obstruction at a common boundary.

## Implementation notes

Indices start at zero as in `ThroughFormation`. All comparisons between labels are local
to the sites in question. The label on the reading domain may have order larger than its
reading scale, so we keep the truncation in the definition of the index.

## References

Core `prop:membership-through`(a), `def:evaluation-pairs`, `def:chain-pair`,
`eq:nested-layers`, `eq:through-gain`, `prop:third-pair-base`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.ThroughFormation

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {n R : ℕ} {P : OperationParams} {T : ThroughFormation}

/-- The geometry at one level of Core `prop:membership-through`. Only the collars of the
domains and the containment of the label on `X` are needed here. -/
structure Level (𝔟 : BoundaryParams C G) (n : ℕ) (P : OperationParams) where
  term : Label C n
  components : Finset (Finset (C.pi n term.ord_le).Idx)
  smallOld : term.AreSmallOld P components
  Y₁ : Finset (Site C.size)
  Y₂ : Finset (Site C.size)
  Y₃ : Finset (Site C.size)
  Y : Finset (Site C.size)
  collars : term.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y
  j : ℕ
  scale_le : j ≤ n
  X : Finset (Site C.size)
  subset : X ⊆ Y₁
  order : ℕ
  label : Label C order
  contained : ∀ i, X ∩ label.Ω i ⊆ term.Ω i

namespace Level

variable (D : Level 𝔟 n P) (hL : 28 ≤ C.L) {x : Site C.size}

/-- The new index `m` in Core `eq:nested-layers`. -/
def m (x : Site C.size) := (D.smallOld.chainNewSeq hL).toDomSeq.sc x

/-- The index `o` of the term label, giving the unit of the third link. -/
def o (x : Site C.size) := D.term.toDomainSeq.toDomSeq.sc x

/-- The index `ι` read on `X` in Core `def:evaluation-pairs`. -/
def iota (x : Site C.size) := min D.j (D.label.toDomainSeq.toDomSeq.sc x)

/-- The region distinguishing the two kinds of level in Core `prop:membership-through`. -/
def near : Finset (Site C.size) :=
  siteNbhd (D.term.chainNbhd P D.components 2) ((8 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n)

theorem mem_layerOf (hx : x ∈ D.X) : x ∈ layerOf D.label.Ω D.j D.X (D.iota x) := by
  rw [iota, min_comm]
  exact D.label.toDomainSeq.mem_layerOf_min_sc D.j hx

theorem iota_le_o (hx : x ∈ D.X) : D.iota x ≤ D.o x :=
  (min_le_right _ _).trans (D.term.le_sc_iff.2
    (D.contained _ (mem_inter.2 ⟨hx, D.label.le_sc_iff.1 le_rfl⟩)))

theorem o_le_old (x : Site C.size) :
    D.o x ≤ (D.smallOld.chainOldSeq hL).toDomSeq.sc x :=
  (Blocks.DomSeq.mem_iff _ _ _).1 ((DomainSeq.mem_toDomSeq_Ω _).2
    (D.smallOld.Ω_subset_chainOldΩ _ (D.term.le_sc_iff.1 le_rfl)))

theorem o_le_m (x : Site C.size) : D.o x ≤ D.m hL x :=
  (Blocks.DomSeq.mem_iff _ _ _).1 ((DomainSeq.mem_toDomSeq_Ω _).2
    (Label.chainOldΩ_subset_chainNewΩ _ (D.smallOld.Ω_subset_chainOldΩ _
      (D.term.le_sc_iff.1 le_rfl))))

theorem m_le (x : Site C.size) : D.m hL x ≤ n :=
  (D.smallOld.chainNewSeq hL).le_of_mem_of_eq_empty
    ((DomainSeq.mem_toDomSeq_Ω _).1 (Blocks.DomSeq.mem_sc _ x))
    Label.AreSmallOld.chainNewSeq_Ω_succ

/-- The enlargement of the third domain in Core `def:chain-pair`. -/
def outer : Finset (Site C.size) := (C.pi n D.term.ord_le).enlargeSites 1 D.Y₃

theorem Y₃_subset : D.Y₃ ⊆ D.Y :=
  ((C.pi n D.term.ord_le).subset_enlargeSites 1 _).trans D.collars.third

theorem X_subset_Y₃ : D.X ⊆ D.Y₃ := D.subset.trans (D.collars.subset₁₂.trans D.collars.subset₂₃)

/-- Core `def:chain-pair` supplies a whole cube width around `Y₃`. -/
theorem siteNbhd_subset : siteNbhd D.Y₃ (C.M * C.L ^ n) ⊆ D.Y := by
  refine subset_trans ?_ D.collars.third
  simpa only [mul_one, CubeSystem.pi_side] using
    (C.pi n D.term.ord_le).siteNbhd_subset_enlargeSites 1 D.Y₃

/-- At a common boundary `Y₃^∼ = Y₁` of consecutive levels, a proper nonempty domain
already has a neighbour outside. The extra hypothesis of `exists_isChainBase` cannot
hold in this case. Core `def:chain-pair` asks only for `Y₃^∼ ⊆ Y`. -/
theorem not_siteNbhd_enlarge_subset {A : Finset (Site C.size)} (h : D.outer = A)
    (hne : A.Nonempty) {z : Site C.size} (hz : z ∉ A) : ¬ siteNbhd D.outer 2 ⊆ A := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨u, v, hu, hv, huv, -⟩ := exists_boundary_pair_dinf_le A hy hz
  rw [h]
  exact fun hs ↦ hv (hs (mem_siteNbhd.2 ⟨u, hu, by rw [dinf_comm]; omega⟩))

end Level

/-- The adjacent domain and layer comparisons of Core `prop:membership-through`(a),
including the choice of the levels of the second kind. -/
structure Geometry (T : ThroughFormation) (𝔟 : BoundaryParams C G) (R : ℕ) where
  large : 28 ≤ C.L
  level : ∀ r : Fin (R + 1), Level 𝔟 (T.n r) (T.P r)
  kind : ∀ r : Fin (R + 1), T.second r.val ↔ ((level r).X ∩ (level r).near).Nonempty
  scale : ∀ s r : Fin (R + 1), s.val + 1 = r.val → T.n r ≤ (level s).j
  domain : ∀ s r : Fin (R + 1), s.val + 1 = r.val → (level r).Y ⊆ (level s).X
  layer : ∀ s r : Fin (R + 1), s.val + 1 = r.val → ∀ x ∈ (level r).Y,
    (level r).m large x ≤ (level s).iota x

namespace Geometry

variable (D : T.Geometry 𝔟 R) {s r : Fin (R + 1)} {x : Site C.size}

/-- Core `eq:nested-layers`, with membership in every intervening domain. -/
theorem nested_layers (hs : s < r) (hx : x ∈ (D.level r).Y) :
    x ∈ (D.level s).X ∧ (D.level r).m D.large x ≤ (D.level s).iota x ∧
      (D.level s).iota x ≤ (D.level s).o x ∧ (D.level s).o x ≤ (D.level s).m D.large x := by
  induction r using Fin.induction with
  | zero => exact absurd hs (not_lt_of_ge (Fin.zero_le _))
  | succ r ih =>
    have he : r.castSucc.val + 1 = r.succ.val := rfl
    have hm := D.layer _ _ he x hx
    have hX := D.domain _ _ he hx
    have ho := (D.level r.castSucc).iota_le_o hX
    have hn := (D.level r.castSucc).o_le_m D.large x
    rcases (show s ≤ r.castSucc by omega).eq_or_lt with rfl | h
    · exact ⟨hX, hm, ho, hn⟩
    obtain ⟨h₁, h₂, h₃⟩ := ih h ((D.level _).Y₃_subset ((D.level _).X_subset_Y₃ hX))
    exact ⟨h₁, hm.trans (ho.trans (hn.trans h₂)), h₃⟩

theorem Y_subset_X (hs : s < r) : (D.level r).Y ⊆ (D.level s).X :=
  fun _ hx ↦ (D.nested_layers hs hx).1

theorem Y_subset_Y₁ (hs : s < r) : (D.level r).Y ⊆ (D.level s).Y₁ :=
  (D.Y_subset_X hs).trans (D.level s).subset

theorem X_anti (hs : s ≤ r) : (D.level r).X ⊆ (D.level s).X := by
  rcases hs.eq_or_lt with rfl | h
  · exact Subset.rfl
  exact (D.level r).X_subset_Y₃.trans ((D.level r).Y₃_subset.trans (D.Y_subset_X h))

theorem m_le_o (hs : s < r) (hx : x ∈ (D.level r).Y) :
    (D.level r).m D.large x ≤ (D.level s).o x :=
  (D.nested_layers hs hx).2.1.trans (D.nested_layers hs hx).2.2.1

/-- Containment of the label sequence at the sites of `X` in Core `prop:membership-through`.
This holds even for indices above the reading scale. -/
theorem label_subset (hs : s ≤ r) (i : ℕ) :
    (D.level r).X ∩ (D.level r).label.Ω i ⊆ (D.level s).term.Ω i := by
  rcases hs.eq_or_lt with rfl | h
  · exact (D.level _).contained i
  intro x hx
  have hi := (D.level r).term.le_sc_iff.2 ((D.level r).contained i hx)
  exact (D.level s).term.le_sc_iff.1 (hi.trans (((D.level r).o_le_m D.large x).trans
    (D.m_le_o h ((D.level r).Y₃_subset ((D.level r).X_subset_Y₃ (mem_inter.1 hx).1)))))

/-- The new unit is no larger than the unit of the earlier third link
(Core `eq:nested-layers`). -/
theorem spacingAt_le (hs : s < r) (hx : x ∈ (D.level r).Y) :
    ((D.level r).smallOld.chainNewSeq D.large).spacingAt x ≤
      (D.level s).term.toDomainSeq.spacingAt x :=
  C.spacing_monotone (D.m_le_o hs hx)

/-- Comparison with the old sequence as used in Core `prop:third-pair-base`. -/
theorem spacingAt_le_old (hs : s < r) (hx : x ∈ (D.level r).Y) :
    ((D.level r).smallOld.chainNewSeq D.large).spacingAt x ≤
      ((D.level s).smallOld.chainOldSeq D.large).spacingAt x :=
  C.spacing_monotone ((D.m_le_o hs hx).trans ((D.level s).o_le_old D.large x))

/-- The additional two lattice steps around the enlarged domain required by
`exists_isChainBase` fit when there is an intermediate level. -/
theorem siteNbhd_enlarge_subset (hs : s.val + 1 < r.val) :
    siteNbhd (D.level r).outer 2 ⊆ (D.level s).Y₁ := by
  let t : Fin (R + 1) := ⟨s.val + 1, by omega⟩
  have hrt : (D.level r).outer ⊆ (D.level t).Y₃ :=
    (D.level r).collars.third.trans ((D.Y_subset_X (s := t) (r := r) hs).trans
      (D.level t).X_subset_Y₃)
  have hM : 2 ≤ C.M := by
    have h := 𝔟.eMc_add_two_le
    exact le_trans (by have := D.large; omega : 2 ≤ C.L)
      (le_self_pow₀ C.L_pos (by omega : C.eM ≠ 0))
  exact (siteNbhd_mono hrt (hM.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))).trans
    ((D.level t).siteNbhd_subset.trans (D.Y_subset_Y₁ (s := s) (r := t) (by simp [t, Fin.lt_def])))

/-- Core `eq:through-gain`. For the earlier operation with its component domain
`Y₁` on the order grid, the gain in the later units belongs to `[0,1]` and decays
with the difference of the old and the later orders. -/
theorem unitGainOn_le (hs : s < r) (B : ROperationParams) (hB : B.toOperationParams = T.P s)
    {Y : Finset (C.pi (T.n s) (D.level s).term.ord_le).Idx}
    (hY : Cubes.IsUnionOfComponents (D.level s).components Y)
    (he : (D.level s).Y₁ ⊆ (C.pi (T.n s) (D.level s).term.ord_le).unionSites Y)
    {w : ℝ} (hw : w = (D.level s).term.unitGainOn B (D.level s).components Y (D.level r).Y
      ((D.level r).smallOld.chainNewSeq D.large).spacingAt) :
    0 ≤ w ∧ w ≤ 1 ∧ (T.n r ≤ B.oldOrder (T.n s) →
      w ≤ (C.L : ℝ) ^ 2 * ((C.L : ℝ) ^ (B.oldOrder (T.n s) - T.n r))⁻¹) := by
  subst w
  have hp (x : Site C.size) (_ : x ∈ (D.level r).Y) :
      0 ≤ ((D.level r).smallOld.chainNewSeq D.large).spacingAt x := (C.spacing_pos _).le
  refine ⟨Label.unitGainOn_nonneg hp, Label.unitGainOn_le_one hp (fun _ hx ↦ D.spacingAt_le hs hx),
    fun hn ↦ ?_⟩
  have ho : (D.level s).term.AreSmallOld B.toOperationParams (D.level s).components :=
    hB.symm ▸ (D.level s).smallOld
  rw [← C.spacing_div_spacing_eq_inv_pow hn]
  exact ho.unitGainOn_le_mul_div hY ((D.Y_subset_Y₁ hs).trans he) (C.spacing_pos _).le hp
    fun x _ ↦ C.spacing_monotone ((D.level r).m_le D.large x)

end Geometry

end CoreLean.WilsonLoop.ThroughFormation
