module

public import CoreLean.WilsonLoop.Core.ConstructionClassMinimiser
public import CoreLean.WilsonLoop.Core.ThroughLayersRegular
public import CoreLean.WilsonLoop.Proof.LowerRootMove
public import CoreLean.WilsonLoop.Proof.LowerScaleRegular

/-!
# The gauge field of a minimiser root at the cells of the lower scales

Core `prop:lower-scale-chain`, "The smoothness of the pairs", case (a), at a minimiser root of
`def:evaluation-pairs`(i): the base `U` is critical for the sequence of the root, with plaquettes of
at most `α_l (a₀/a_l)²` in its domains, and `α_l` is a multiple of a coupling threshold.  The
threshold `a₀ᵛ` of `thm:minimiser` in the definition of the class is not small.  The small constant
comes from the plaquettes: the sequence is cut at the index `p = i - 1`, the averages of `U` are
data regular with the constant `2L²α_p` for the cut sequence, and `U` is their minimal
configuration, so that it is regular with the constant `2L²B₃α_p` (`regularFields_cut`, the proof of
`lem:layer-base`(i)).

## Main statements

* `MinimiserRoot.IsAdmissible.mem_regularFields_truncate`: the base of a root is regular for the cut
  sequence with a constant proportional to its plaquettes.
* `MinimiserRoot.IsAdmissible.exists_regularField`: the regular field about a cell, for a trivial
  and for a nontrivial base.
* `exists_hasCurrentGauge_minimiserRoot`: the gauge of the cell for the base of a root.
* `TermArgument.baseRead_of_move_eqOnInterior`: the data of `lem:base-smooth` for a field over a
  smooth gauge field with its own current.

## Implementation notes

A root is read with the index `m` of its class, which is the order of the chain in
`prop:lower-scale-chain` and not the scale `j` of the cell; the layer `i` of the cell is at most
`m`.  The condition on the plaquettes is stated with a number `a ≥ 0` above `α_p`, since `α_p`
itself may be negative if the domain has no plaquette.

## References

Core `prop:lower-scale-chain`, `def:evaluation-pairs`(i), `cor:through-layers`(i),
`lem:layer-base`(i), `thm:minimiser`, `sec:regular-values` ("The gauge of the cell").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Blocks Finset SupportField

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Root

variable {C : CubeSystem} {A : ConstructionNumbers C G} {R : ℕ} [NeZero R] {d : MinimiserRoot A R}
  {n m p : ℕ} {ℓ : Label C n} {X : Finset (Site C.size)}

/-- **The base of a minimiser root is regular in proportion to its plaquettes** (Core
`cor:through-layers`(i), `lem:layer-base`(i), `thm:minimiser`(i), (ii)): if the plaquettes of the
base in the domain of the index `p ≤ m` are at most `a (a₀/a_p)²`, `a` small, the base is regular
with the constant `2L²B₃ a` for the sequence of the root without its domains above `p`. -/
theorem MinimiserRoot.IsAdmissible.mem_regularFields_truncate (h : d.IsAdmissible ℓ m X)
    (hK : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG) (hp : p ≤ C.k) {a : ℝ} (ha : 0 ≤ a)
    (hαa : d.α p ≤ a) (hc : (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L)
    (hs : 2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc) :
    SupportField.restrict d.W.sites d.U ∈ regularFields (d.D.truncate p) d.W.sites A.boundary.hG
      (2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a) :=
  hK.regularFields_cut (α := fun _ ↦ a) A.compatible h.block h.separation h.regular h.axial
    h.critical (DomainSeq.hasSmallPlaquettesOn_cut (α := fun _ ↦ a) ha (fun _ _ _ _ _ ↦ le_rfl)
      fun i hi q hq ↦ (h.plaquettes i (hi.trans hp) q hq).trans (mul_le_mul_of_nonneg_right
        ((h.α_mono (Set.mem_Iic.2 (hi.trans hp)) (Set.mem_Iic.2 hp) hi).trans hαa) (sq_nonneg _)))
    ha (by linarith) hs

variable {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}

/-- The centre of a cell lies in the cube `Q_*(□)` (Core `lem:cell-smooth`). -/
theorem Label.centre_mem_lowerCellCube : (C.pi j hj).centre b ∈ ℓ.lowerCellCube hj b :=
  mem_siteBox.2 (by simp)

/-- **The regular field of a minimiser root about a cell** (Core `prop:lower-scale-chain`, case (a):
"at a minimiser root `U` is critical for the sequence of a root whose layer at the points of
`Q_*(□)` has an index of at least `i`"): for a cell of a layer `j + 2 ≤ i ≤ m` whose cube is
contained in the set `X` of the root, the base agrees on `X` with a field which is regular with the
constant `2L²B₃ a` for a sequence of domains with a block size of at least `M` and a separation of
at least `27`, whose domain of the index `i - 1` contains the sites within the distance
`2 M a_{i-1}` of the centre of the cell.  For a trivial base the field is the trivial one and the
sequence is that of the label. -/
theorem MinimiserRoot.IsAdmissible.exists_regularField (h : d.IsAdmissible ℓ m X)
    (hK : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG) (hi : j + 2 ≤ ℓ.cellLayer hj b)
    (him : ℓ.cellLayer hj b ≤ m) (hQ : ℓ.lowerCellCube hj b ⊆ X) {a : ℝ} (ha : 0 ≤ a)
    (hαa : d.α (ℓ.cellLayer hj b - 1) ≤ a)
    (hc : (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L)
    (hs : 2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc) :
    ∃ (e : ℕ) (he : e ≤ C.mT) (T : ℕ) (_ : NeZero T) (D : DomainSeq C.toScales e he T)
      (W : Finset (Site C.size)) (V : GField G C.size), C.eM ≤ e ∧ 27 ≤ T ∧
      siteBox ((C.pi j hj).centre b) (2 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆
        D.Ω (ℓ.cellLayer hj b - 1) ∧ D.Ω 1 ⊆ W ∧
      SupportField.restrict W V ∈ regularFields D W A.boundary.hG (2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a) ∧
      EqOnBondsIn X d.U.toConfig V.toConfig := by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hnk := ℓ.ord_le
  have hbox : siteBox ((C.pi j hj).centre b) (2 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆
      ℓ.Ω (ℓ.cellLayer hj b - 1) :=
    (siteBox_mono _ (Nat.mul_le_mul_right _ (by norm_num))).trans (Label.siteBox_centre_subset_Ω hi)
  by_cases hU : SupportField.restrict d.W.sites d.U = 1
  · refine ⟨C.eM, C.eM_le_mT, 27, inferInstance, ℓ.toDomainSeq, univ, 1, le_rfl, le_rfl, hbox,
      subset_univ _, one_mem_regularFields (mul_nonneg (mul_nonneg (by positivity)
        A.K.B₃_nonneg) ha), fun e he ↦ ?_⟩
    exact congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      (congrFun hU ⟨e, bondsIn_mono h.support he⟩)
  · refine ⟨d.e, d.he, R, inferInstance, d.D.truncate (ℓ.cellLayer hj b - 1), d.W.sites, d.U,
      h.large hU, h.separation, ?_, ?_,
      h.mem_regularFields_truncate hK (by omega) ha hαa hc hs, .refl _ _⟩
    · rw [DomainSeq.truncate_Ω_of_le le_rfl]
      refine fun x hx ↦ h.domains hU _ (by omega) (mem_inter.2 ⟨hbox hx, mem_siteNbhd.2
        ⟨_, mem_inter.2 ⟨hQ Label.centre_mem_lowerCellCube, ?_⟩, (mem_siteBox.1 hx).trans ?_⟩⟩)
      · exact ℓ.Ω_one_subset_support (by omega) (ℓ.toDomainSeq.Ω_anti
          (by omega : 1 ≤ ℓ.cellLayer hj b - 1) (hbox (mem_siteBox.2 (by simp))))
      · rw [mul_assoc]
        exact Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right C.L_pos (by omega)))
    · rw [DomainSeq.truncate_Ω_of_le (by omega)]
      exact d.W.Ω_one_subset

end Root

omit [NeZero N] [CompactSpace G.carrier] in
/-- The gauge of the cell reads the configuration on the bonds of `Q_*(□)` only (Core
`sec:regular-values`, "The gauge of the cell"). -/
theorem Label.HasCurrentGauge.congr {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
    {b : (C.pi j hj).Idx} {hG : G.LieInput} {U V : Config N C.size} {t β' : ℝ}
    (h : ℓ.HasCurrentGauge hj b hG U t β') (hUV : EqOnBondsIn (ℓ.lowerCellCube hj b) U V) :
    ℓ.HasCurrentGauge hj b hG V t β' := by
  obtain ⟨i', hi, u, A, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hg : EqOnBondsIn (ℓ.lowerCellCube hj b) (U.gauge fun x ↦ u x) (V.gauge fun x ↦ u x) :=
    hUV.gauge fun _ _ ↦ rfl
  exact ⟨i', hi, u, A, h₁, fun e he ↦ (hg e he).symm.trans (h₂ e he), h₃, h₄, h₅, fun e he ↦ by
    rw [← current_congr_of_eqOnBondsIn _ hG hg he]; exact h₆ e he⟩

/-- **The gauge of the cell at a minimiser root** (Core `prop:lower-scale-chain`, case (a);
`sec:regular-values`, "The gauge of the cell"): for a block size which is not too small and every
`t > 0` there is an `α > 0` such that the base of a root of `def:evaluation-pairs`(i), and each of
its transforms by a gauge transformation with values in `G`, has on `Q_*(□)` the gauge of the cell
with the constant `t`, if its plaquettes in the domain of the index `i - 1` are at most
`a (a₀/a_{i-1})²` with `2L²B₃ a ≤ α`.  Here `i ≥ j + 2` is the layer of the cell in the label of the
root. -/
theorem exists_hasCurrentGauge_minimiserRoot [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ α : ℝ, 0 < α ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → ∀ {A : ConstructionNumbers C G},
        A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG →
      ∀ {R : ℕ} [NeZero R] {d : MinimiserRoot A R} {n m : ℕ} {ℓ : Label C n}
        {X : Finset (Site C.size)}, d.IsAdmissible ℓ m X →
      ∀ {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
        ℓ.cellLayer hj b ≤ m → ℓ.lowerCellCube hj b ⊆ X →
      ∀ {a : ℝ}, 0 ≤ a → d.α (ℓ.cellLayer hj b - 1) ≤ a →
        (C.L : ℝ) ^ 2 * a ≤ regAvgSmallConst G A.boundary.r C.L →
        2 * ((C.L : ℝ) ^ 2 * a) ≤ A.K.εStar A.Kd A.boundary.eMc →
        2 * (C.L : ℝ) ^ 2 * A.K.B₃ * a ≤ α →
      ∀ u : Site C.size → G.carrier, ∀ β' ∈ Set.Ioc 0 βd,
        ℓ.HasCurrentGauge hj b hG (d.U.toConfig.gauge fun x ↦ u x) t β' := by
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_of_mem_regularFields_domainSeq (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨α, hα, H⟩ := H hβd ht heM
  refine ⟨α, hα, ?_⟩
  intro C hCL hCe A hK R _ d n m ℓ X h j hj b hi him hQ a ha hαa hc hs haα u β' hβ
  obtain ⟨e, he, T, _, D, W, V, heM', hT, hD, hW, hV, hUV⟩ :=
    h.exists_regularField hK hi him hQ ha hαa hc hs
  have hV' := gauge_mem_regularFields (regularFields_mono haα hV) u
  refine (H hCL hCe ℓ hi D heM' hT hD hW hV' (V.gauge u) β' hβ).congr fun e he ↦ ?_
  have h₁ : ((SupportField.restrict W V).gauge u).extend (V.gauge u) = V.gauge u := by
    rw [SupportField.extend_gauge, SupportField.extend_restrict]
  rw [h₁]
  exact ((hUV.mono hQ).symm.gauge (u := fun x ↦ u x) fun _ _ ↦ rfl) e he

section Move

variable {C : CubeSystem} {hG : G.LieInput} {X : Finset (Site C.size)} {j i : ℕ} {s t β β' : ℝ}
  {Pe : Type*} {A : TermArgument N C.size Pe}

omit [CompactSpace G.carrier] in
/-- **A field over a smooth gauge field, read with its current** (Core `lem:base-smooth`,
`prop:lower-scale-chain`, case (a): "the forms of the difference being zero"): if an argument reads
on `X` the pair `(W, J(W))` of a field `W = e^{ia₀B}U` with the bounds of `lem:base-smooth` over a
smooth gauge field `U`, it has the data of that lemma. -/
theorem TermArgument.baseRead_of_move_eqOnInterior {U W : Config N C.size} {B : Form1 N C.size}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (he : (A.pairOn X).EqOnInterior (PairOn.ofCurrent (C.spacing 0) hG X W))
    (hpath : IsGeodesicallyConvexAt X (C.spacing i))
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 32)) (ht : (base_smooth hG).choose * (s + s + s) ≤ t)
    (hsm : IsSmoothPair G j β (C.spacing j / C.spacing i) s β'
      (PairOn.ofCurrent (C.spacing 0) hG X U))
    (hB : BaseSmooth.Move hG X (C.spacing i) β s U B W) :
    Nonempty (A.BaseRead (C := C) hG X j i β t β') := by
  have ha := C.spacing_pos i
  have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hW : EqOnBondsIn X W A.config := fun b hb ↦ (congrFun he.1 ⟨b, hb⟩).symm
  have hc := he.trans (hW.eqOnInterior_ofCurrent (C.spacing 0) hG)
  have hpos := hs.1
  have hz (Y : Site C.size → Prop) : BaseComponent U Y (C.spacing i) β s (0 : Form0 N C.size) :=
    ⟨fun _ _ ↦ by simpa using by positivity, fun x z _ _ _ _ γ _ ↦ by
      simpa [Ad] using mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg (mul_nonneg
        (C.spacing_pos 0).le (Nat.cast_nonneg _)) ha.le) _)⟩
  refine ⟨{ Y := X
            contains := Finset.Subset.refl _
            paths := hpath
            s := s
            τ := s
            d := s
            hs := hs'
            hτ := hs'
            hd := hs'
            small := by linarith [hs.2]
            bound := ht
            U := U
            B := B
            F := 0
            real_base := hU
            smooth := hsm
            move := ⟨hW.symm.trans hB.eq, hB.mem, hB.norm_le, hB.grad, fun e he ↦ ?_⟩
            entry := ?_
            size := ⟨fun _ _ ↦ hz _, hz _, fun _ _ ↦ by simpa using by positivity⟩ }⟩
  · rw [← current_congr_of_eqOnBondsIn _ hG hW he]
    exact hB.current_le e he
  · refine (SecondEntryForms.isFormOf_zero _ _ _ _).congr_interior fun e he ↦ ?_
    exact (sub_eq_zero.mpr (hc.2 e he)).symm

end Move

end CoreLean.WilsonLoop

end
