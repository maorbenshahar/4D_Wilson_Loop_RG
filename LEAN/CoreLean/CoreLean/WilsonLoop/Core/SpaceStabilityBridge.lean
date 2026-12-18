import CoreLean.SS4g
import CoreLean.WilsonLoop.Core.MovedPairConfig
import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# Our pairs as upstream's pairs, for the estimates of `prop:space-stability`(i)

Upstream proves the bounds of the second entry of the moved pair (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:space-stability`(i):
`RetainedSmallField.Kprime_sup`, `Kprime_holder`, `pprime_sup`) for its pairs, which satisfy
`RetainedSmallField.PairConditions` on a set of the torus.  Upstream's condition (iii) bounds
the plaquettes of the complex configuration `𝐔` of both orientations, ours (with the Core) the
positively oriented ones; the other orientation is the inverse,
`|𝐔(∂p)⁻¹ - 1| ≤ ‖𝐔(∂p)⁻¹‖ |𝐔(∂p) - 1| ≤ 2 |𝐔(∂p) - 1|` (`hs_inv_sub_one_le`).  So a
representative of our `def:pair-space` with the constant `α₀` is, on the closed union of the
cells of `X`, a pair of upstream's with the constant `2α₀` (`IsPairSpaceRep.pairConditions`).
Upstream's estimates read `α₀` through their smallness only, so they apply.  This file provides
the bridge and the passage of their conclusions back to our lattice.

## Main statements

* `CoreLean.hs_inv_sub_one_le`: `|V⁻¹ - 1| ≤ 2|V - 1|` for `√N |V - 1| ≤ 1/2`.
* `CoreLean.WilsonLoop.DomainSeq.pairBox_subset_toTorus`: upstream's box of a pair of sites lies
  in the closed union of the cells of `X` when the sites of our box hull lie in `X`.
* `CoreLean.WilsonLoop.holderBoundOn_D1_of_holder2On_le`: upstream's Hölder number of `D_U 𝐀`
  is a Hölder bound of ours.
* `CoreLean.WilsonLoop.norm_le_of_supInteriorOn_le`: upstream's supremum over the interior bonds
  bounds the form at our interior bonds.
* `CoreLean.WilsonLoop.IsPairSpaceRep.pairConditions`: our representatives are upstream's, with
  the plaquette constant `2α₀`.
* The transports of `D_U𝐀`, `D^*_U D_V 𝐀` and of the remainder `𝐅(𝐔, 𝐀)`
  (`D1_cast_apply_cast`, `Ds2_D1_cast_apply_cast`, `currentRemainder_cast_apply_cast`).

## Implementation notes

* The transport lemmas of the differences belong in `Lattice/ConfigCast.lean`, next to `plaq_cast`
  (as `Dfw_cast` does); they are here because that module has about 545 downstream modules.

## References

* Core `prop:space-stability`(i), `def:pair-space`, `def:local-divergence-form`, `eq:holder`,
  `lem:current-expansion`.
-/

open Set Complex

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The other orientation of a plaquette near `1`**: `|V⁻¹ - 1| ≤ 2|V - 1|` in the
Hilbert–Schmidt norm when `√N |V - 1| ≤ 1/2`, since then `‖V - 1‖ ≤ 1/2` and `‖V⁻¹‖ ≤ 2`. -/
theorem hs_inv_sub_one_le [NeZero N] {V : GLN} (hV : Real.sqrt N * hs ((V : Mat) - 1) ≤ 1 / 2) :
    hs (((V⁻¹ : GLN) : Mat) - 1) ≤ 2 * hs ((V : Mat) - 1) := by
  have hV₁ : ‖(V : Mat) - 1‖ ≤ 1 / 2 := (opNorm_le_sqrt_mul_hs _).trans hV
  have hinv := (CubeGaugeArith.norm_inv_sub_one_le (V : Mat) hV₁).2.1
  rw [Ring.inverse_unit] at hinv
  have e : ((V⁻¹ : GLN) : Mat) - 1 = ((V⁻¹ : GLN) : Mat) * (1 - (V : Mat)) := by
    rw [mul_sub, mul_one, Units.inv_mul]
  rw [e, SupportCont.hs_sub_comm (V : Mat) 1]
  exact (hs_mul_le_opNorm_mul_hs _ _).trans
    (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))

/-- The `valMinAbs` of a coordinate of a transported site is that of the site. -/
theorem Site.valMinAbs_cast_apply (h : n = n') (y : Site n) (ν : Fin 4) :
    (y.cast h ν).valMinAbs = (y ν).valMinAbs := by
  subst h
  rfl

namespace WilsonLoop

open Lattices LatticePaths SupportCont SequenceOperators RetainedGauge RetainedVariational
  RetainedSmallField

/-! ### Transports of the differences and of the remainder -/

section Cast

variable [NeZero n'] (h : n = n') (a : ℂ)

/-- `D_U 𝐀` of transported fields at a transported site is transported. -/
theorem D1_cast_apply_cast (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a (U.cast h) (Form1.cast h A) μ ν (x.cast h) = D1 a U A μ ν x := by
  subst h
  rfl

/-- `D^*_U (D_V 𝐀)` of transported fields at a transported site is transported. -/
theorem Ds2_D1_cast_apply_cast (U V : Config N n) (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    Ds2 a (U.cast h) (D1 a (V.cast h) (Form1.cast h A)) μ (x.cast h) = Ds2 a U (D1 a V A) μ x := by
  subst h
  rfl

/-- The remainder `𝐅(𝐔, 𝐀)` of `eq:current-expansion` of transported fields at a transported
site is transported. -/
theorem currentRemainder_cast_apply_cast {G : GaugeGroup N} (hG : G.LieInput) (U : Config N n)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    currentRemainder a hG (U.cast h) (Form1.cast h A) μ (x.cast h) =
      currentRemainder a hG U A μ x := by
  subst h
  rfl

end Cast

/-! ### Upstream's numbers back on our lattice -/

section ReadBack

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

include hX in
/-- **Upstream's supremum over the interior bonds of `X'` bounds a form at the transported
interior bonds of `X`.** -/
theorem norm_le_of_supInteriorOn_le {p : Form1 N (SequenceAverages.N0 S')} {c : ℝ}
    (hp : supInteriorOn S' X' p ≤ c) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn X) :
    ‖p b.1 (b.2.cast h)‖ ≤ c :=
  (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S') ↦
      IsInteriorBond S' (fineSet S' X') q.1 q.2) (f := fun q ↦ ‖p q.1 q.2‖)
    (a := (b.1, b.2.cast h)) ((isInteriorBond_fineSet_cast_iff hX).2 hb)).trans hp

/-- **Upstream's Hölder number of `D_U 𝐀` is a Hölder bound of ours**: if upstream's Hölder
number (`holder2On`) on `X'` of the transported `D_U 𝐀`, along the transported configuration
`V`, is at most `c ≥ 0`, and upstream's box of every pair of sites whose box hull lies in `X` lies
in `X'`, then `c` is a Hölder bound of `D_U 𝐀` on `X` (`HolderBoundOn` with the cells `plaqCell`).
The components `μ = ν`, which upstream's number omits, vanish. -/
theorem holderBoundOn_D1_of_holder2On_le {a : ℂ} {U V : Config N n} {A : Form1 N n} {j : ℕ}
    {β c : ℝ} (hc : 0 ≤ c)
    (hgeo : ∀ μ ν x x', (∀ z ∈ boxHull (((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _) ∪
      (displacement x x' +ᵥ ((squareOffsets μ ν : Finset (Fin 4 → ℤ)) : Set _))), ofs x z ∈ X) →
      pairBox S' (squareOffsets μ ν) (squareOffsets_nonempty _ _) (x.cast h) (x'.cast h) ⊆ X')
    (hK : holder2On S' X' j (V.cast h) β (D1 a (U.cast h) (Form1.cast h A)) ≤ c) :
    HolderBoundOn V X X (S'.L ^ j) (fun i : Fin 4 × Fin 4 ↦ plaqCell i.1 i.2)
      (fun i ↦ D1 a U A i.1 i.2) c β := by
  subst h
  simp only [Site.cast_rfl] at hgeo
  rw [Config.cast_rfl, Form1.cast_rfl] at hK
  rw [plaqCell_eq_squareOffsets]
  refine HolderBoundOn.of_holderNormOn_le S'.Lpos hc hK fun i x x' hf _ hhull ↦
    ⟨fun hii ↦ hf ?_, hgeo i.1 i.2 x x' hhull⟩
  funext y
  simp [D1, hii]

end ReadBack

/-- **Upstream's box of a pair of sites lies over the cells of `X`** when the sites of our box
hull of the cells `O` at `x` and at `x'` lie in `X`: a point of the real box is within `a₀/2` of
an integer point of the box in every coordinate, which is a site of the hull. -/
theorem DomainSeq.pairBox_subset_toTorus {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) {X : Finset (Site S.size)} {O : Finset (Fin 4 → ℤ)}
    (hO : O.Nonempty) {x x' : Site S.size}
    (hX : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
      ofs x z ∈ X) :
    pairBox D.toSeqDom O hO (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0) ⊆ S.toTorus X := by
  rintro w ⟨t, ht, rfl⟩
  set h := D.size_eq_N0
  have ha : 0 < SequenceAverages.a0 D.toSeqDom := SequenceAverages.a0_pos _
  set lo : Fin 4 → ℤ := fun ν ↦ min 0 (displacement x x' ν) + O.inf' hO (fun o ↦ o ν)
  set hi : Fin 4 → ℤ := fun ν ↦ max 0 (displacement x x' ν) + O.sup' hO (fun o ↦ o ν)
  have hd (ν : Fin 4) : ((x'.cast h) ν - (x.cast h) ν).valMinAbs = displacement x x' ν := by
    rw [← Pi.sub_apply, ← Site.cast_sub, Site.valMinAbs_cast_apply]
    rfl
  -- a point of the real box is within `a₀/2` of an integer point of the box
  have key (ν : Fin 4) : ∃ m : ℤ, (x ν).val + lo ν ≤ m ∧ m ≤ (x ν).val + hi ν ∧
      |t ν / SequenceAverages.a0 D.toSeqDom - m| ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := ht ν
    simp only [hd, Site.val_cast_apply] at h₁ h₂
    obtain ⟨o, ho⟩ := hO
    have hlo : lo ν ≤ hi ν :=
      add_le_add min_le_max ((O.inf'_le (fun o ↦ o ν) ho).trans (O.le_sup' (fun o ↦ o ν) ho))
    refine exists_int_mem_Icc_abs_sub_le_half (by omega) ?_ ?_
    · rw [le_div_iff₀ ha]
      push_cast
      nlinarith
    · rw [div_le_iff₀ ha]
      push_cast
      nlinarith
  choose m hm using key
  set z : Fin 4 → ℤ := fun ν ↦ m ν - (x ν).val
  have hz : z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))) := by
    refine mem_boxHull_union_vadd_of_forall_mem_Icc hO fun ν ↦ ⟨?_, ?_⟩
    · have := (hm ν).1
      simp only [z, lo] at this ⊢
      omega
    · have := (hm ν).2.1
      simp only [z, hi] at this ⊢
      omega
  have hofs : ofs 0 m = ofs x z := by
    funext ν
    simp only [ofs, z, Pi.add_apply, Pi.zero_apply, zero_add]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  refine S.coe_mem_toTorus_of_abs_sub_le (y := m) (hofs ▸ hX z hz) fun ν ↦ ?_
  have hη : SequenceAverages.a0 D.toSeqDom = eta S.L S.k := by
    rw [D.a0_toSeqDom, S.eta_eq_spacing_zero]
  have e : t ν - eta S.L S.k * m ν =
      SequenceAverages.a0 D.toSeqDom * (t ν / SequenceAverages.a0 D.toSeqDom - m ν) := by
    rw [hη, mul_sub, mul_div_cancel₀ _ (hη ▸ ha).ne']
  rw [e, abs_mul, abs_of_pos ha, ← hη]
  linarith [mul_le_mul_of_nonneg_left (hm ν).2.2 ha.le]

/-! ### Our representatives as upstream's pairs -/

section Bridge

variable [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  (D : DomainSeq C.toScales C.eM he R) {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG D.toSeqDom} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ}
  {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}

/-- **Our representatives are upstream's pairs, with the plaquette constant `2α₀`** (Core,
`def:pair-space`): on the closed union of the cells of `X`, a representative of
`def:pair-space` with the constants `α₀, α₁, γ₀ ≥ 0`, `√N α₀ ≤ 1/2`, satisfies upstream's
conditions (i)–(iii) (`PairConditions`) with the constants `(2α₀, α₁, γ₀)`.  Upstream bounds the
plaquettes of both orientations; those of the other orientation of the complex configuration are
bounded with `2α₀` (`hs_inv_sub_one_le`). -/
theorem IsPairSpaceRep.pairConditions (hq : IsPairSpaceRep C G Q.βd Q.Br j α₀ α₁ γ₀ q U A')
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hγ₀ : 0 ≤ γ₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 2) :
    PairConditions Q j (C.toTorus X) (2 * α₀) α₁ γ₀ (pairOnEquiv (D.ef_preimage_toTorus X) q)
      (U.toSupportedOfEq (D.ef_preimage_toTorus X))
      (restrictForm D.toSeqDom (C.toTorus X) (Form1.cast D.size_eq_N0 A')) := by
  have hX := D.ef_preimage_toTorus X
  have hj := C.spacing_pos j
  set ε := (C.spacing 0 / C.spacing j) ^ 2
  have hε₀ : 0 ≤ ε := sq_nonneg _
  have hε : ε ≤ 1 :=
    pow_le_one₀ (div_nonneg (C.spacing_pos 0).le hj.le)
      ((div_le_one hj).2 (C.spacing_monotone j.zero_le))
  have h₂ : α₀ * ε ≤ 2 * α₀ * ε := mul_le_mul_of_nonneg_right (by linarith) hε₀
  have hcast (y : Site (SequenceAverages.N0 D.toSeqDom)) :
      ∃ x : Site C.size, x.cast D.size_eq_N0 = y :=
    ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  obtain ⟨F, hF, hs⟩ := hq.size
  refine ⟨fun b ↦ hq.J_mem _, hq.upstream_eq D, U.toSupportedOfEq_mem hX, ?_, ?_,
    hq.upstream_form_mem D, hq.upstream_sup1On_le D hα₁, ?_, ?_, ?_⟩
  · -- (i) the plaquettes of the real part, of both orientations
    intro μ ν y _ hP
    obtain ⟨x, rfl⟩ := hcast y
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX, plaq_cast, D.a0_toSeqDom,
      D.sp_toSeqDom]
    have := plaqDev_le_of_forall_mem_plaquettesIn (V := U.extend 1)
      (mul_nonneg hα₀ hε₀) hq.plaq_le ((plaqIn_fineSet_cast_iff hX).1 hP)
    rw [coe_plaqDev] at this
    exact this.trans h₂
  · -- (i) the gauges on the boxes
    intro B hB
    obtain ⟨v, A, h₁, -, h₃, h₄, h₅⟩ := hq.boxGaugeG D hB
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX]
    have hsp := Lattices.sp_pos (k := D.toSeqDom.k) D.toSeqDom.Lpos j
    have hside : 0 ≤ boxSide D.toSeqDom j B / sp D.toSeqDom.L D.toSeqDom.k j * Q.Br := by
      refine mul_nonneg (div_nonneg ?_ hsp.le) (zero_le_one.trans Q.one_le_Br)
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hsp.le)
    have k := mul_le_mul_of_nonneg_left (show α₀ ≤ 2 * α₀ by linarith) hside
    exact ⟨v, A, h₁, h₃, fun μ z hz hz' ↦ (h₄ μ z hz hz').trans k,
      fun μ ν z h₀ h₁' h₂' h₃' ↦ (h₅ μ ν z h₀ h₁' h₂' h₃').trans k⟩
  · -- (ii) the gradient of the form
    have := hq.upstream_supGradOn_le D hα₁
    rwa [← SupportField.supportedConfigValue_toSupportedOfEq hX] at this
  · -- (iii) the plaquettes of the pair, of both orientations
    intro μ ν y hne hP
    obtain ⟨x, rfl⟩ := hcast y
    have hp := (plaqIn_fineSet_cast_iff hX).1 hP
    rw [pairConfig_eq_cast hX, Equiv.symm_apply_apply, plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hq.plaq_pair_le (x, μ, ν) (mem_plaquettesIn.2 ⟨hlt, hp⟩)).trans h₂
    · have h₀ := hq.plaq_pair_le (x, ν, μ) (mem_plaquettesIn.2 ⟨hlt, plaqCorners_comm x μ ν ▸ hp⟩)
      rw [plaq_swap q.toConfig ν μ x]
      refine (hs_inv_sub_one_le ?_).trans (by linarith)
      have := mul_le_mul_of_nonneg_left (h₀.trans (mul_le_of_le_one_right hα₀ hε))
        (Real.sqrt_nonneg N)
      linarith
  · -- (iii) the second entry
    rw [SupportField.supportedConfigValue_toSupportedOfEq hX]
    exact ⟨hγ₀, _, _, _, hF.divergenceFormsOn D hG hs hγ₀⟩

end Bridge

end WilsonLoop

end CoreLean
