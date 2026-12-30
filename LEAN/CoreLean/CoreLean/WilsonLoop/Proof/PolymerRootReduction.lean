module

public import CoreLean.LatticeExpCount
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Order
public import CoreLean.WilsonLoop.Proof.GroupWeight

/-!
# Moving the root of a polymer vertex — [WL] `eq:root-reduction`

## Main definitions

`polymerRootRate` and `polymerRootCount` give the rate and shell series of
[WL] `eq:count-constants`. The cost of moving the root from the window to the
polymer is `MarkedConstituent.rootCharge`.

## Main statements

* `Blocks.card_filter_dinf_eq_le` counts a shell on any four-dimensional torus.
* `rootedSumLE_of_polymerRootCharge` transfers a bound at polymer cubes to the
  windows for arbitrary nonnegative weights.
* `DressedLoopForm.IsDressed.rootedSumLE_polymerWeight` applies the transfer to
  the weights of [WL] `eq:vertex-weights`, for both classes of polymer vertices.
  `summable_and_tsum_polymerWeight_le` gives the corresponding series bound.

## Implementation notes

A vertex is a quadruple. The group witnessing membership in a vertex set is
used only for geometry. The finite sums range over distinct canonical vertices.
The shell argument counts a point once for each maximising coordinate, which
also bounds the degenerate shells at zero and at half the period.

## References

[WL] `lem:cube-set-sizes`(ii), `eq:polymer-reach`, `prop:rooted-sums`(iv),(v)
and `prop:collar-count`.
-/

@[expose] public section

open Finset SimpleGraph

noncomputable section

namespace CoreLean

/-- The shell count in [WL] `eq:root-reduction`. Each of four coordinates can
attain the maximum for at most two residues. -/
theorem Blocks.card_filter_dinf_eq_le {n : ℕ} [NeZero n] (x : Pt n) (t : ℕ) :
    #{y : Pt n | dinf x y = t} ≤ 8 * (2 * t + 1) ^ 3 := by
  classical
  let ball := univ.filter fun z : ZMod n ↦ cd z ≤ t
  let ends := univ.filter fun z : ZMod n ↦ cd z = t
  let face (μ : Fin 4) := Fintype.piFinset fun ν ↦ if ν = μ then ends else ball
  have hb : #ball ≤ 2 * t + 1 := by
    simpa [ball] using card_filter_cd_sub_le (0 : ZMod n) t
  have hf (μ : Fin 4) : #(face μ) ≤ 2 * (2 * t + 1) ^ 3 := by
    unfold face
    rw [Fintype.card_piFinset,
      ← mul_prod_erase univ _ (mem_univ μ), ite_eq_left rfl]
    refine Nat.mul_le_mul (card_cd_fiber_le t) ?_
    calc
      _ ≤ ∏ _ν ∈ univ.erase μ, (2 * t + 1) := prod_le_prod fun ν hν ↦ by
        rw [ite_eq_right (mem_erase.mp hν).1]
        exact hb
      _ = _ := by simp
  have hmap : ∀ y ∈ univ.filter (fun y ↦ dinf x y = t), x - y ∈ univ.biUnion face := by
    intro y hy
    have hd := (mem_filter.mp hy).2
    obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun μ ↦ cd (x μ - y μ)
    refine mem_biUnion.mpr ⟨μ, mem_univ _, Fintype.mem_piFinset.mpr fun ν ↦ ?_⟩
    split_ifs with h
    · subst ν
      exact mem_filter.mpr ⟨mem_univ _, hμ.symm.trans hd⟩
    · exact mem_filter.mpr ⟨mem_univ _, (cd_le_dinf x y ν).trans_eq hd⟩
  refine (card_le_card_of_injOn (x - ·) hmap sub_right_injective.injOn).trans
    ((card_biUnion_le_card_mul _ _ _ fun μ _ ↦ hf μ).trans_eq ?_)
  simp [← mul_assoc]

namespace WilsonLoop

open Blocks

/-- The rate `c_p` for polymer vertices in [WL] `eq:count-constants`. -/
def polymerRootRate (ν Λ u : ℝ) (L : ℕ) : ℝ :=
  min (1 / (28800 * Λ)) (ν * L / (1152 * Λ * u))

/-- Positivity of the polymer rate of [WL] `eq:count-constants`. -/
theorem polymerRootRate_pos {ν Λ u : ℝ} {L : ℕ}
    (hν : 0 < ν) (hΛ : 0 < Λ) (hu : 0 < u) (hL : 0 < L) :
    0 < polymerRootRate ν Λ u L := by
  unfold polymerRootRate
  positivity

/-- The shell series `C_root` of [WL] `eq:count-constants`, at rate `r = c_p`. -/
def polymerRootCount (r : ℝ) : ℝ :=
  ∑' t : ℕ, 8 * (2 * (t : ℝ) + 1) ^ 3 * Real.exp (-(r * max ((t : ℝ) - 1) 0))

/-- The shell series of [WL] `eq:count-constants` converges at every positive rate. -/
theorem summable_polymerRootCount {r : ℝ} (hr : 0 < r) :
    Summable fun t : ℕ ↦
      8 * (2 * (t : ℝ) + 1) ^ 3 * Real.exp (-(r * max ((t : ℝ) - 1) 0)) := by
  have hs := ((Real.summable_pow_mul_exp_neg_nat_mul 3 hr).comp_injective
    (add_left_injective 1)).mul_right (Real.exp (2 * r))
  refine (hs.mul_left 64).of_nonneg_of_le (fun _ ↦ by positivity) fun t ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_assoc, ← Real.exp_add]
  have hm : -(r * max ((t : ℝ) - 1) 0) ≤ -r * ((t : ℝ) + 1) + 2 * r := by
    nlinarith [le_max_left ((t : ℝ) - 1) 0]
  rw [← mul_assoc 8, ← mul_assoc 64]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr hm) (by positivity) (by positivity)
  calc
    _ ≤ 8 * (2 * ((t : ℝ) + 1)) ^ 3 := by gcongr; linarith
    _ = _ := by ring

/-- The total decay from a cube is bounded independently of the period
([WL] `eq:root-reduction`). -/
theorem sum_exp_dinf_le_polymerRootCount {n : ℕ} [NeZero n] (x : Pt n)
    {r : ℝ} (hr : 0 < r) :
    ∑ y : Pt n, Real.exp (-(r * max ((dinf x y : ℝ) - 1) 0)) ≤ polymerRootCount r := by
  let φ (t : ℕ) := Real.exp (-(r * max ((t : ℝ) - 1) 0))
  rw [sum_comp φ (dinf x)]
  refine le_trans (sum_le_sum fun t _ ↦ ?_)
    ((summable_polymerRootCount hr).sum_le_tsum _ fun _ _ ↦ by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_dinf_eq_le x t)
    (Real.exp_pos _).le

/-- Moving two sites to their cube centres costs at most one cube width
([WL] `lem:cube-set-sizes`(ii) to `eq:root-reduction`). -/
theorem CubeGrid.dinf_sub_one_le_of_mem_sites {n : ℕ} [NeZero n] (g : CubeGrid n)
    {Δ Δ₀ : g.Idx} {x y : Site n} (hx : x ∈ g.sites Δ) (hy : y ∈ g.sites Δ₀)
    {R : ℝ} (h : (dinf x y : ℝ) ≤ R * g.side) :
    max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ R := by
  have hside : 0 < (g.side : ℝ) := Nat.cast_pos.mpr g.side_pos
  have hx' := g.dinf_centre_cubeOf_le x
  have hy' := g.dinf_centre_cubeOf_le y
  rw [mem_sites.mp hx, dinf_comm] at hx'
  rw [mem_sites.mp hy] at hy'
  have hd : g.side * dinf Δ Δ₀ ≤ dinf x y + g.side := by
    rw [← g.dinf_centre_centre]
    have h₁ := dinf_triangle (g.centre Δ) x (g.centre Δ₀)
    have h₂ := dinf_triangle x y (g.centre Δ₀)
    omega
  have hd' : (g.side : ℝ) * dinf Δ Δ₀ ≤ dinf x y + (g.side : ℝ) := by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hside).mp
  rw [max_mul_of_nonneg _ _ hside.le, zero_mul]
  exact max_le (by linarith) ((Nat.cast_nonneg _).trans h)

/-- The finite covering argument of [WL] `eq:root-reduction`. A vertex with
window `K v` can be charged to any cube of its nonempty polymer `M v`.
This also allows the enlarged cluster families of [WL] `prop:collar-count`. -/
theorem rootedSumLE_of_polymerRootCharge {n : ℕ} [NeZero n] {V : Type*}
    {K M : V → Finset (Pt n)} {p : V → Prop} {f g : V → ℝ} {r B : ℝ}
    (hr : 0 < r) (hf : ∀ v, p v → 0 ≤ f v) (hne : ∀ v, p v → (M v).Nonempty)
    (hg : ∀ v, p v → ∀ x ∈ K v, ∀ y ∈ M v, r * max ((dinf x y : ℝ) - 1) 0 ≤ g v)
    (hB : RootedSumLE M p (fun v ↦ f v * Real.exp (g v)) B) :
    RootedSumLE K p f (polymerRootCount r * B) := by
  classical
  intro x s hs
  let a (y : Pt n) := r * max ((dinf x y : ℝ) - 1) 0
  calc
    ∑ v ∈ s, f v ≤ ∑ v ∈ s, ∑ y : Pt n, if y ∈ M v then f v else 0 := by
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨y, hy⟩ := hne v (hs v hv).2
      simpa only [hy, ↓reduceIte] using
        (single_le_sum (f := fun z ↦ if z ∈ M v then f v else 0)
          (fun z _ ↦ ite_nonneg (hf v (hs v hv).2) le_rfl) (mem_univ y))
    _ = ∑ y : Pt n, ∑ v ∈ s with y ∈ M v, f v := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ y : Pt n, Real.exp (-a y) * B := by
      refine sum_le_sum fun y _ ↦ ?_
      have hy := hB y (s.filter fun v ↦ y ∈ M v) fun v hv ↦
        ⟨(mem_filter.mp hv).2, (hs v (mem_filter.mp hv).1).2⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le)
      rw [mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨hv, hyv⟩ := mem_filter.mp hv
      obtain ⟨hx, hp⟩ := hs v hv
      have hcost : a y ≤ g v := hg v hp x hx y hyv
      rw [mul_left_comm, ← Real.exp_add]
      exact le_mul_of_one_le_right (hf v hp) (Real.one_le_exp_iff.mpr (by linarith))
    _ ≤ polymerRootCount r * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_exp_dinf_le_polymerRootCount x hr) (hB.nonneg x)

end WilsonLoop

end CoreLean

/-- The series form of a finite rooted bound, as in [WL] `eq:root-reduction`.
Nonnegativity is needed only on the family being summed. -/
theorem SimpleGraph.RootedSumLE.summable_and_tsum_le {V X : Type*} {K : V → Finset X}
    {p : V → Prop} {f : V → ℝ} {B : ℝ} (h : RootedSumLE K p f B)
    (hf : ∀ v, p v → 0 ≤ f v) (x : X) :
    (Summable fun v : {v // x ∈ K v ∧ p v} ↦ f v) ∧
      ∑' v : {v // x ∈ K v ∧ p v}, f v ≤ B := by
  have hle (s : Finset {v // x ∈ K v ∧ p v}) : ∑ v ∈ s, f v ≤ B := by
    have hb := h x (s.map (Function.Embedding.subtype _)) fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := mem_map.mp hv
      exact u.property
    rwa [sum_map] at hb
  have hn : 0 ≤ fun v : {v // x ∈ K v ∧ p v} ↦ f v := fun v ↦ hf v v.property.2
  exact ⟨summable_of_sum_le hn hle, Real.tsum_le_of_sum_le hn hle⟩

namespace CoreLean.WilsonLoop

open Blocks

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace MarkedConstituent

omit [DecidableEq κ]

variable (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- The additional exponent `g(v)` of [WL] `eq:root-reduction`. -/
def rootCharge (ν : ℝ) : ℝ :=
  M.cubeCount / 1600 + ν / 64 * ∑ W ∈ M.touched, (W.2.size + 1)

/-- The charge depends only on the quadruple ([WL] `eq:root-reduction`). -/
@[simp] theorem rootCharge_forgetLinks (ν : ℝ) :
    M.forgetLinks.rootCharge ν = M.rootCharge ν := by
  simp [rootCharge]

/-- The rate times the geometric bound is paid by the charge. Each member's
contribution to the reach is in units of `1 / L` ([WL] `eq:polymer-reach`,
`eq:root-reduction`). -/
theorem polymerRootRate_mul_reachHat_le {ν Λ u : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ)
    (hu : 1 ≤ u) :
    polymerRootRate ν Λ u C.L * (9 * Λ * M.reachHat u) ≤ M.rootCharge ν := by
  have hu' : 0 < u := by linarith
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [reachHat, rootCharge, ← mul_assoc, mul_add, mul_sum, mul_sum]
  refine add_le_add ?_ (sum_le_sum fun W _ ↦ ?_)
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)) ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) M.cubeCount]
  have hs := W.2.size_pos
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)) ?_
  field_simp
  nlinarith [mul_pos hu' hs]

end MarkedConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

local notation "Vertex" => MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
  (TermGroup C γ t.label.ord_le)

namespace StepGroup

variable (A : StepGroup hk' F P)

/-- Every polymer vertex comes from a marked constituent, including when
`vertexOf` was applied to a touched member ([WL] `eq:vertex-weights`). -/
theorem exists_forgetLinks_eq_of_mem_vertexSet {v : Vertex} (hv : .inr v ∈ A.vertexSet) :
    ∃ M, .inr M ∈ A.constituents ∧ M.forgetLinks = v := by
  classical
  obtain ⟨u, hu, he⟩ := mem_image.mp hv
  rcases u with ((W | o) | M)
  · rw [vertexOf] at he
    split at he
    · rename_i h
      exact ⟨_, h.choose_spec.1, Sum.inr.inj he⟩
    · contradiction
  · simp [vertexOf] at he
  · exact ⟨M, hu, Sum.inr.inj he⟩

end StepGroup

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
  (hΛ : 2 ≤ Λ) (hL : 81 * Λ ≤ C.L)

include hF hP hγ hΛ hL

/-- [WL] `lem:cube-set-sizes`(ii) on cube indices, with the loss of one
cube width in `eq:root-reduction`. -/
theorem StepGroup.dinf_sub_one_le_of_mem_vertexCubes (A : StepGroup hk' F P)
    {M : Vertex} (hM : .inr M ∈ A.constituents) {Δ Δ₀}
    (h : Δ ∈ M.vertexCubes Λ) (h₀ : Δ₀ ∈ M.polymer) :
    max ((dinf Δ Δ₀ : ℝ) - 1) 0 ≤ 9 * Λ * M.reachHat (unitConstant Λ) := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    A.exists_dinf_le_of_mem_vertexCubes hF hP hγ hΛ hL hM h h₀
  exact (C.pi (k + 1) hk').dinf_sub_one_le_of_mem_sites hx hy hxy

namespace DressedLoopForm.IsDressed

variable {p : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le) → Prop}
  (hp : ∀ v, p v → ∃ A : StepGroup hk' F P, .inr v ∈ A.vertexSet)
  {B : ℝ}

include hp

/-- [WL] `eq:root-reduction` for any nonnegative weight on a family of
occurring quadruples. Each quadruple contributes once, even if many groups
give the same vertex. -/
theorem rootedSumLE_vertexCubes {ν : ℝ} (hν : 0 < ν) {f : Vertex → ℝ}
    (hf : ∀ v : Vertex, p v → 0 ≤ f v)
    (hB : RootedSumLE (fun v : Vertex ↦ v.polymer) p (fun v ↦ f v * Real.exp (v.rootCharge ν)) B) :
    RootedSumLE (fun v : Vertex ↦ v.vertexCubes Λ) p f
      (polymerRootCount (polymerRootRate ν Λ (unitConstant Λ) C.L) * B) := by
  have hΛ' : 0 < Λ := by linarith
  have hu := one_le_unitConstant (by linarith : 1 ≤ Λ)
  have hr := polymerRootRate_pos hν hΛ' (lt_of_lt_of_le zero_lt_one hu) C.L_pos
  refine rootedSumLE_of_polymerRootCharge hr hf ?_ ?_ hB
  all_goals
    intro v hv
    obtain ⟨A, hA⟩ := hp v hv
    obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  · exact A.isTerm.polymer_nonempty M hM
  intro Δ hΔ Δ₀ h₀
  rw [MarkedConstituent.vertexCubes_forgetLinks] at hΔ
  rw [MarkedConstituent.rootCharge_forgetLinks]
  exact (mul_le_mul_of_nonneg_left
    (A.dinf_sub_one_le_of_mem_vertexCubes hF hP hγ hΛ hL hM hΔ h₀) hr.le).trans
    (M.polymerRootRate_mul_reachHat_le hν hΛ' hu)

/-- The common reduction for [WL] `prop:rooted-sums`(iv),(v) with the weight
`w(v) exp(2 b(v))` of `eq:vertex-weights`. The predicate selects either class
and the weight may include the extra activities of `prop:collar-count`. -/
theorem rootedSumLE_polymerWeight {w : Vertex → ℝ} (hw : ∀ v : Vertex, p v → 0 ≤ w v)
    (hB : RootedSumLE (fun v : Vertex ↦ v.polymer) p (fun v ↦ w v *
      Real.exp (2 * (c.ν * #(v.vertexCubes Λ)) + v.rootCharge c.ν)) B) :
    RootedSumLE (fun v : Vertex ↦ v.vertexCubes Λ) p
      (fun v ↦ w v * Real.exp (2 * (c.ν * #(v.vertexCubes Λ))))
      (polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) * B) := by
  refine hF.rootedSumLE_vertexCubes hP hγ hΛ hL hp c.ν_pos
    (fun v hv ↦ mul_nonneg (hw v hv) (Real.exp_pos _).le) ?_
  simpa only [Real.exp_add, mul_assoc] using hB

/-- The series version of [WL] `eq:root-reduction`, with any uniform upper
bound for the sums on the right. Summability is part of both bounds. -/
theorem summable_and_tsum_polymerWeight_le {w : Vertex → ℝ}
    (hw : ∀ v : Vertex, p v → 0 ≤ w v)
    (hB : ∀ Δ₀ : (C.pi (k + 1) hk').Idx,
      (Summable fun v : {v : Vertex | Δ₀ ∈ v.polymer ∧ p v} ↦
        w v * Real.exp (2 * (c.ν * #(v.val.vertexCubes Λ)) + v.val.rootCharge c.ν)) ∧
      ∑' v : {v : Vertex | Δ₀ ∈ v.polymer ∧ p v},
        w v * Real.exp (2 * (c.ν * #(v.val.vertexCubes Λ)) + v.val.rootCharge c.ν) ≤ B)
    (Δ : (C.pi (k + 1) hk').Idx) :
    (Summable fun v : {v : Vertex | Δ ∈ v.vertexCubes Λ ∧ p v} ↦
      w v * Real.exp (2 * (c.ν * #(v.val.vertexCubes Λ)))) ∧
    ∑' v : {v : Vertex | Δ ∈ v.vertexCubes Λ ∧ p v},
        w v * Real.exp (2 * (c.ν * #(v.val.vertexCubes Λ))) ≤
      polymerRootCount (polymerRootRate c.ν Λ (unitConstant Λ) C.L) * B := by
  refine (hF.rootedSumLE_polymerWeight hP hγ hΛ hL hp hw ?_).summable_and_tsum_le
    (fun v hv ↦ mul_nonneg (hw v hv) (Real.exp_pos _).le) Δ
  intro Δ₀ s hs
  exact ((hB Δ₀).1.sum_le_tsum_subtype (s := {v : Vertex | Δ₀ ∈ v.polymer ∧ p v})
    s hs fun v hv ↦ mul_nonneg (hw v hv.2) (Real.exp_pos _).le).trans (hB Δ₀).2

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
