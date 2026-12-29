module

public import CoreLean.WilsonLoop.Core.ComponentEvaluationBounds
public import CoreLean.WilsonLoop.Core.PieceConnected
public import CoreLean.WilsonLoop.Core.PieceLinking
public import CoreLean.WilsonLoop.Core.PieceReach
public import CoreLean.WilsonLoop.Core.FieldReachedComponents

/-!
# The outer cubes in the real lumped term — Core `prop:lumped-real`

We use the three expansions of `lem:term-pieces`(iii) and a minimising choice of the
inner cubes of each nonzero piece. For this upper bound one linking of `lem:piece-domain`
per piece suffices. At fixed domain the triples sum as in `cor:assigned-terms`(iii).
The spare exponential is kept separate from the bound on the action on the polydisc.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open ParamExp Cubes

namespace Cubes

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι]
  {J : ι → Finset (Fin 4 → ZMod m)} {U : Finset (Fin 4 → ZMod m)}

/-- Stop just before entering a source, as in the definition of `m°` in
Core `lem:term-pieces`(iii). Vertices of the source need not be active. -/
private theorem touching_beside (hJ : ∀ x ∈ U, ∃ i, x ∈ J i)
    (S : Finset (Fin 4 → ZMod m)) :
    (wallGraph (ZMod m)).touchingPart (S ∪ U) U ∩ S ⊆
      (wallGraph (ZMod m)).touchingPart S (besideSources J) := by
  let Γ := wallGraph (ZMod m)
  let B := Γ.touchingPart S (besideSources J)
  have h : Γ.touchingPart (S ∪ U) U ⊆ U ∪ B := by
    refine SimpleGraph.touchingPart_subset_of_adj (fun _ _ hu ↦ mem_union_left _ hu) ?_
    intro a ha _ b hb hab
    rcases mem_union.1 hb with hb | hb
    · apply mem_union_right
      rcases mem_union.1 ha with ha | ha
      · obtain ⟨i, hi⟩ := hJ a ha
        exact SimpleGraph.mem_touchingPart_of_mem hb
          (mem_besideSources.2 ⟨i, a, hi, .inr hab.symm⟩)
      obtain ⟨hs, hh⟩ := SimpleGraph.mem_touchingPart.1 ha
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hh
      obtain ⟨-, hx, hr⟩ := SimpleGraph.mem_part_componentsIn.1 hx
      exact SimpleGraph.mem_touchingPart.2 ⟨hb, not_disjoint_iff.2 ⟨x,
        SimpleGraph.mem_part_componentsIn.2 ⟨hb, hx, (hab.symm.reachableIn hb hs).trans hr⟩, hx'⟩⟩
    · exact mem_union_left _ hb
  intro x hx
  obtain ⟨hx, hs⟩ := mem_inter.1 hx
  rcases mem_union.1 (h hx) with hu | hu
  · obtain ⟨i, hi⟩ := hJ x hu
    exact SimpleGraph.mem_touchingPart_of_mem hs (mem_besideSources.2 ⟨i, x, hi, .inl rfl⟩)
  exact hu

/-- The source part of the locality in Core `lem:term-pieces`(ii), in the form for the
Schwarz estimate and the minimisation in (iii). -/
theorem ReadsActiveComponents.dependsOnReached_besideSources
    {N : Finset (Fin 4 → ZMod m)} {A σ : Fin 3 → Finset (Fin 4 → ZMod m)}
    {r : ℝ} {f : (Fin 3 → (Fin 4 → ZMod m) → ℂ) → ℂ}
    (hf : ReadsActiveComponents N (fun _ ↦ U) A σ r f)
    (hJ : ∀ x ∈ U, ∃ i, x ∈ J i) (hr : 0 < r) (j : Fin 3)
    (s) (hs : s ∈ admissibleParams N σ r) :
    DependsOnReached (fun S ↦ (wallGraph (ZMod m)).touchingPart S (besideSources J))
      (σ j ∪ N) r fun t ↦ f (Function.update s j t) := by
  have hid : DependsOnReached id (σ j ∪ N) r (fun t ↦ f (Function.update s j t)) := by
    intro S _ p _ hp
    have he : S.piecewise p 0 = p := by
      ext i
      by_cases hi : i ∈ S <;> simp [hi, hp]
    rw [id, he]
  exact ((hf.dependsOnReached j s hs).inter hid hr).mono
    (fun S _ ↦ (inter_subset_inter inter_subset_right Subset.rfl).trans (touching_beside hJ S)) hr

end Cubes

namespace Label.LeftBehindValues

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {Q : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {ι : Type*} (v : ℓ.LeftBehindValues ι) {κ₁ F : ℝ}

/-- Inputs at the outer cube of (K4), Core `lem:piece-domain`, `lem:term-pieces`(ii),(iii).
The action bound is needed only on the parameter sets of the triples in this body. -/
structure CubeExpansion (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : Finset (C.pi n ℓ.ord_le).Idx) (Δ : (C.pi n ℓ.ord_le).Idx) (κ₁ F : ℝ) : Prop where
  /-- The set in the grid is the enlarged singleton, with no extra part. -/
  geometry : PieceGeometry (fun Z : 𝒳 ↦ Z.1)
    (fun Z : 𝒳 ↦ (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior Z.1))
    (enlarge {Δ}) ∅ (C.R n)
  /-- Dependence on the active components, on the specified discs. -/
  active : ∀ σ ∈ tailTriples ℓ 𝒳 X Δ,
    ReadsActiveComponents (innerCubes (fun Z : 𝒳 ↦ Z.1)) (fun _ ↦ ℓ.interiorCubes 𝒳)
      (ℓ.precedingDomains 𝒳 (enlarge {Δ}) σ) σ (Real.exp κ₁) fun t ↦
        v.cubeAction Δ (ℓ.pieceRegions 𝒳 (enlarge {Δ}) σ)
          ((ℓ.pieceRegions 𝒳 (enlarge {Δ}) σ).parameters t)
  /-- Bound before expansion. -/
  bound : ∀ σ ∈ tailTriples ℓ 𝒳 X Δ, ∀ t ∈ admissibleParams
      (innerCubes (fun Z : 𝒳 ↦ Z.1)) σ (Real.exp κ₁),
    ‖v.cubeAction Δ (ℓ.pieceRegions 𝒳 (enlarge {Δ}) σ)
      ((ℓ.pieceRegions 𝒳 (enlarge {Δ}) σ).parameters t)‖ ≤ F

variable {v} {Δ : (C.pi n ℓ.ord_le).Idx}

/-- A nonzero outer piece can be charged in full to a single linked domain through
its cube, with the count of Core `lem:piece-domain`(iii). -/
theorem CubeExpansion.exists_linked (h : v.CubeExpansion 𝒳 X Δ κ₁ F)
    (h𝒳 : ℓ.AreSmallOld Q 𝒳) (hR : 4 < C.R n) (hκ : 1 ≤ κ₁)
    {σ} (hs : σ ∈ tailTriples ℓ 𝒳 X Δ)
    (hne : ℓ.pieceOf 𝒳 (enlarge {Δ}) σ (v.cubeAction Δ) ≠ 0) :
    ∃ Y ∈ Cubes.domains (C.pi n ℓ.ord_le).num, Δ ∈ Y ∧ (∀ i, σ i ⊆ Y) ∧
      ∃ q : ℕ, C.R n < q ∧ (∑ i, #(σ i)) ≤ q ∧
        (C.pi n ℓ.ord_le).linSize Y ≤ 80 + 420 * (q : ℝ) ∧
        ‖ℓ.pieceOf 𝒳 (enlarge {Δ}) σ (v.cubeAction Δ)‖ ≤ F * Real.exp (-(κ₁ - 1) * q) := by
  classical
  let J := fun Z : 𝒳 ↦ (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior Z.1)
  let W := fun Z : 𝒳 ↦ Z.1
  have hr := Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)
  have hf := h.active σ hs
  have hd := hf.dependsOnReached_besideSources (J := J) (by
    intro x hx
    obtain ⟨Z, hz, hx⟩ := mem_biUnion.1 hx
    exact ⟨⟨Z, hz⟩, hx⟩) (Real.exp_pos _)
  have hjoin (i : Fin 3) : ∃ T, IsMinimalJoin W J (σ i) T := by
    obtain ⟨T, ht, hσ⟩ := exists_subset_of_stagesCoeff_ne_zero hr hf.analyticOnNhd i (hd i) hne
    obtain ⟨T', hT', hh, hc⟩ := exists_card_eq_joinNumber ht hσ
    exact ⟨T', hT', hh, hc⟩
  choose T hT using hjoin
  have ht : ∀ i < 3, IsMinimalJoin W J (outerCubes σ i) (outerCubes T i) := by
    intro i hi
    simpa only [outerCubes, dite_eq_left hi] using hT ⟨i, hi⟩
  obtain ⟨hs', _, hn⟩ := mem_filter.1 hs
  have ho : ∀ i < 3, Disjoint (outerCubes σ i) (innerCubes W) := by
    intro i hi
    rw [outerCubes, dite_eq_left hi]
    exact disjoint_left.2 fun _ hx ↦ mem_compl.1
      (mem_powerset.1 (Fintype.mem_piFinset.1 hs' ⟨i, hi⟩) hx)
  have hc := h𝒳.connected_pieceIndex hR h.geometry.isConn_term
    (show ℓ.IsLocalPiece 𝒳 (enlarge {Δ}) σ (v.cubeAction Δ) from
      ⟨_, hr, _, fun _ x hx ↦ by
        obtain ⟨Z, hz, hx⟩ := exists_mem_of_mem_interiorCubes hx
        exact mem_innerCubes.2 ⟨⟨Z, hz⟩, subset_enlargeIter _ _ hx⟩, hf⟩) hne
  unfold pieceIndex at hc
  rw [← union_empty (enlarge {Δ})] at hc
  obtain ⟨Λ, hΛ⟩ := (h.geometry.pieceLinkings_nonempty_and_card_le ht hc).1
  obtain ⟨hy, hsub, -⟩ := h.geometry.linkedUnion_spec ht hΛ
  refine ⟨_, mem_domains.2 hy, hsub (subset_enlarge _ (mem_singleton_self _)), ?_,
    CubeGrid.pieceCount (g := C.pi n ℓ.ord_le) W J (outerCubes σ) 3, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hx' : x ∈ outerCubes σ i ∪ outerCubes T i := mem_union_left _ (by
      rwa [outerCubes_apply])
    exact SimpleGraph.subset_linkedUnion (mem_pieceMembers.2
      (.inr ⟨i, i.2, mem_components.2 ⟨x, hx', rfl⟩⟩)) (self_mem_component hx')
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
    exact CubeGrid.lt_pieceCount h.geometry ho ht i.2
      (by rw [outerCubes_apply]; exact nonempty_iff_ne_empty.2 hi)
  · rw [CubeGrid.pieceCount, ← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun i _ ↦ by rw [outerCubes_apply]; exact Nat.le_add_right _ _
  · refine (CubeGrid.linSize_linkedUnion_le h.geometry ho ht hc hΛ).trans
      (add_le_add_left ?_ _)
    have hcard : (#(enlarge {Δ}) : ℝ) ≤ 81 := by
      exact_mod_cast CubeGrid.card_enlarge_singleton_le Δ
    exact (CubeGrid.linSize_le_card_sub_one h.geometry.isConn_term).trans (by linarith)
  · rw [CubeGrid.pieceCount, ← Fin.sum_univ_eq_sum_range]
    simp only [outerCubes_apply]
    exact norm_stagesCoeff_le_exp_joinNumber hκ hf.analyticOnNhd (h.bound σ hs) hd

private theorem sum_triples_le {g : CubeGrid C.size} {Y : Finset g.Idx}
    (hy : IsConn Y) {a : ℝ} (ha : 3 * 2 ^ 9 * Real.exp (-a) ≤ 1) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Y.powerset),
      Real.exp (-a * (∑ i, #(σ i) : ℕ)) ≤ Real.exp (1 + g.linSize Y) := by
  classical
  have he : ∑ Z ∈ Y.powerset, Real.exp (-a) ^ #Z = (Real.exp (-a) + 1) ^ #Y := by
    simpa using sum_pow_mul_eq_add_pow (Real.exp (-a)) 1 Y
  have hh := sum_pow' Y.powerset (fun Z ↦ Real.exp (-a) ^ #Z) 3
  rw [he] at hh
  simp_rw [mul_comm (-a), Real.exp_nat_mul, ← prod_pow_eq_pow_sum]
  rw [← hh]
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp _) #Y) 3).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  have h := g.card_le_two_pow_nine_mul hy
  have hd := CubeGrid.linSize_nonneg (g := g) Y
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h (Real.exp_pos (-a)).le,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + g.linSize Y by positivity)]

private theorem spare_exp {a d : ℝ} {R q k : ℕ}
    (ha : 0 ≤ a) (hκ : 420 * (kappaC + 1) + 2 * a ≤ κ₁ - 1)
    (hr : R < q) (hk : k ≤ q) (hd : d ≤ 80 + 420 * (q : ℝ)) :
    Real.exp (-(κ₁ - 1) * q) ≤ Real.exp (80 * (kappaC + 1) - a * R - (kappaC + 1) * d) *
      Real.exp (-a * k) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h₁ : (R : ℝ) ≤ q := by exact_mod_cast hr.le
  have h₂ : (k : ℝ) ≤ q := by exact_mod_cast hk
  have := kappaC_pos
  linarith [mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ kappaC + 1 by positivity),
    mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ha]

/-- Core `prop:lumped-real`, outer-cube paragraph. Reserve `a` for the distance and
`a` for counting triples as in `cor:assigned-terms`(iii). We only need the domain
rate `κ_c`, hence pay `420 (κ_c + 1)` for linking and counting. -/
theorem hasAssignedBounds_of_cubeExpansion (h𝒳 : ℓ.AreSmallOld Q 𝒳)
    (hR : 4 < C.R n) (hF : 0 ≤ F) {a : ℝ} (ha : 0 ≤ a)
    (hc : 3 * 2 ^ 9 * Real.exp (-a) ≤ 1)
    (hκ : 420 * (kappaC + 1) + 2 * a ≤ κ₁ - 1)
    (he : ∀ Δ ∈ v.outer ∩ ℓ.bodyCubes X 0, v.CubeExpansion 𝒳 X Δ κ₁ F) :
    v.HasAssignedBounds 𝒳 X (F * Real.exp (80 * (kappaC + 1) + 1 - a * C.R n)) := by
  classical
  intro Δ hΔ
  let g := C.pi n ℓ.ord_le
  let I := tailTriples ℓ 𝒳 X Δ
  let f := fun σ ↦ ℓ.pieceOf 𝒳 (enlarge {Δ}) σ (v.cubeAction Δ)
  let B := fun Y ↦ F * Real.exp (80 * (kappaC + 1) - a * C.R n - (kappaC + 1) * g.linSize Y)
  have hB (Y) : 0 ≤ B Y := mul_nonneg hF (Real.exp_pos _).le
  have key (σ) (hs : σ ∈ I) : ∃ Y ∈ (domains g.num).filter (Δ ∈ ·), f σ ≠ 0 →
      (∀ i, σ i ⊆ Y) ∧ ‖f σ‖ ≤ B Y * Real.exp (-a * (∑ i, #(σ i) : ℕ)) := by
    by_cases hn : f σ = 0
    · exact ⟨{Δ}, mem_filter.2 ⟨mem_domains.2 (isConn_singleton _), mem_singleton_self _⟩,
        fun h ↦ (h hn).elim⟩
    obtain ⟨Y, hy, hd, hsub, q, hr, hk, hl, hb⟩ := (he Δ hΔ).exists_linked h𝒳 hR
      (by linarith [kappaC_pos]) hs hn
    refine ⟨Y, mem_filter.2 ⟨hy, hd⟩, fun _ ↦ ⟨hsub, hb.trans ?_⟩⟩
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (spare_exp ha hκ hr hk hl) hF
  choose! D hm hb using key
  refine ⟨D, hm, fun Y hy ↦ ?_⟩
  let U := I.filter fun σ ↦ D σ = Y
  let V := U.filter fun σ ↦ f σ ≠ 0
  have hv (σ) (hs : σ ∈ V) : (∀ i, σ i ⊆ Y) ∧
      ‖f σ‖ ≤ B Y * Real.exp (-a * (∑ i, #(σ i) : ℕ)) := by
    obtain ⟨hu, hn⟩ := mem_filter.1 hs
    obtain ⟨hi, rfl⟩ := mem_filter.1 hu
    exact hb σ hi hn
  have hsub : V ⊆ Fintype.piFinset (fun _ : Fin 3 ↦ Y.powerset) :=
    fun σ hs ↦ Fintype.mem_piFinset.2 fun i ↦ mem_powerset.2 ((hv σ hs).1 i)
  change ‖∑ σ ∈ U, f σ‖ ≤ _
  rw [← sum_filter_of_ne (p := fun σ ↦ f σ ≠ 0) (fun _ _ h ↦ h)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun σ hs ↦ (hv σ hs).2).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ (Real.exp_pos _).le)).trans
      (sum_triples_le (g := g) (mem_domains.1 (mem_filter.1 hy).1) hc)) (hB Y)).trans_eq ?_
  unfold B g
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- At the rates of Core `cor:assigned-terms`(iii), take its spare half-exponent
`(184 κ - 1261) / 2` and sum the domains through the cube by `eq:domain-sum`. -/
theorem hasCubeTailBound_of_cubeExpansion (h𝒳 : ℓ.AreSmallOld Q 𝒳)
    (hR : 4 < C.R n) (hF : 0 ≤ F) {κ : ℝ} (hκ : kappaC ≤ κ) (hr : 2 ^ 10 * κ ≤ κ₁)
    (he : ∀ Δ ∈ v.outer ∩ ℓ.bodyCubes X 0, v.CubeExpansion 𝒳 X Δ κ₁ F) :
    v.HasCubeTailBound 𝒳 X
      (F * Real.exp (80 * (kappaC + 1) + 1 - (184 * κ - 1261) / 2 * C.R n) *
        PolymerGrid.D7) := by
  have hc : 512 ≤ kappaC := by
    unfold kappaC
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  refine v.hasCubeTailBound_of_assigned (by positivity)
    (hasAssignedBounds_of_cubeExpansion h𝒳 hR hF (by linarith) ?_ (by linarith) he)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp ((184 * κ - 1261) / 2)]

end Label.LeftBehindValues
end CoreLean.WilsonLoop
