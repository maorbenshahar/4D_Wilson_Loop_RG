import CoreLean.WilsonLoop.Core.LinearSize

/-!
# The linear size under the contraction of `l` layers — `lem:contracted-geometry`(iii)

For a union `Z` of cubes of the fine grid `g` (side `a`) and the coarser grid `coarse g h n'`
(side `La`, `L = 2h + 1`), `Z'_l` is the smallest union of coarse cubes which contains `Z^{∼l}`,
the image `(Z^{∼l}).image K` of the `l`-fold enlargement under the parent map `K`.  The Core's
`lem:contracted-geometry`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds its linear size:
for `2l < L` and a connected `Z`,

* `L d'(Z'_l) ≤ (1 + 324 l / L) d(Z) + 162 l`, and
* `L d'(Z'_l; D'_l) ≤ (1 + 486 l / L) d(Z; D)` for every nonempty union `D ⊆ Z` of cubes.

Upstream's `CoreLean.Contracted.Grid.contracted_iii` is the second inequality for `l = 1`.  This
file proves both for every `l`, on upstream's grids of the torus.

## Main statements

* `CoreLean.WilsonLoop.Cubes.near_iff_exists_int`: cubes within distance `r` differ by an integer
  vector of entries at most `r`.
* `CoreLean.Contracted.Grid.enlargeIter_eq_tilde_iterate`,
  `CoreLean.Contracted.Grid.image_K_enlargeIter_succ`: `Z^{∼l}` is upstream's `l`-fold `tilde`,
  and `Z'_{l+1}` is upstream's `prime` of `Z^{∼l}`, so that `Z'_1 = Z'`.
* `CoreLean.Contracted.Grid.dist_centre_le_of_near`,
  `CoreLean.Contracted.Grid.near_of_dist_centre_lt`, `CoreLean.Contracted.Grid.touch_K_of_near`:
  distances of cubes, and fine cubes within distance `L` have touching coarse cubes.
* The three properties of the Core's proof:
  `CoreLean.Contracted.Grid.far_of_forall_not_touch_K` (a coarse cube which touches no cube of
  `D'_l` is far from `D`), `CoreLean.Contracted.Grid.isPreconnected_union_cubes_image_K` (`D'_l`
  is joined to `D` inside `D'_l`), and `CoreLean.Contracted.Grid.exists_seg_near`,
  `CoreLean.Contracted.Grid.exists_seg_of_mem_image_K` (the paths of length `≤ 2la` from a cube
  of `Z` to each cube of `Z'_l`).
* `CoreLean.Contracted.Grid.card_filter_dist_le`: the `81`-cube count.
* `CoreLean.Contracted.Grid.count_mass_of_isPreconnected`: the absolute form of upstream's
  `CoreLean.Contracted.Grid.count_mass`, with one additional ball.
* `CoreLean.Contracted.Grid.le_mul_a_mul_d_add`: a bound for every admissible family bounds the
  linear size.
* `CoreLean.Contracted.Grid.contracted_iii_iterate_abs`,
  `CoreLean.Contracted.Grid.contracted_iii_iterate`: the two inequalities;
  `CoreLean.Contracted.Grid.contracted_iii_iterate_sharp`: the relative one with `324`.

## Implementation notes

The Core covers each strand of an admissible set by a closed walk cut into arcs of length `Ls`,
and counts the cubes `Q` whose added path starts on an arc.  As in upstream's proofs of (iii) and
(v), the arcs are replaced by a measure argument (`CoreLean.Contracted.Grid.count_mass`): at most
`81` of the balls of radius `La/2` about the starting points `x_Q` contain a given point, and the
part of the admissible set in each such ball has length at least `La/2`.  Without `D`, the balls
about the points within `La/2` of one point of the set are counted directly; this is the Core's
additional arc.  The path of the third property is one segment, of length at most `2la`, in the
place of the Core's `m ≤ l` segments.  The relative count gives `324` in the place of the Core's
`486`.

The statements hold for `l = 0` as well; the Core states them for `1 ≤ l`.

## References

* Core, `lem:contracted-geometry`(iii) and its proof; `lem:cube-count`.
-/

open Set Real MeasureTheory

noncomputable section

namespace CoreLean

open Blocks

/-! ### Cubes within distance `r` as integer offsets -/

namespace WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {r : ℕ} {c c' : Fin 4 → ZMod m}

/-- **Cubes within distance `r`** differ by an integer vector whose entries are at most `r` in
absolute value. -/
theorem near_iff_exists_int :
    Near r c c' ↔ ∃ δ : Fin 4 → ℤ, (∀ μ, |δ μ| ≤ r) ∧ c' = c + fun μ ↦ (δ μ : ZMod m) := by
  rw [near_iff']
  constructor
  · intro h
    refine ⟨fun μ ↦ (c' μ - c μ).valMinAbs, fun μ ↦ ?_, funext fun μ ↦ ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · simp [ZMod.coe_valMinAbs]
  · rintro ⟨δ, hδ, rfl⟩ μ
    simp only [Pi.add_apply, add_sub_cancel_left]
    refine (cd_intCast_le _).trans ?_
    have := hδ μ
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

end WilsonLoop.Cubes

/-- A real number within `l + 1/2` of `0` is within `1/2` of an integer within `l` of `0`. -/
theorem Contracted.exists_int_abs_le_abs_sub_le {t : ℝ} {l : ℕ} (ht : |t| ≤ l + 1 / 2) :
    ∃ k : ℤ, |k| ≤ l ∧ |t - k| ≤ 1 / 2 := by
  rw [abs_le] at ht
  set k₀ := ⌈t - 1 / 2⌉
  have h1 : t - 1 / 2 ≤ k₀ := Int.le_ceil _
  have h2 : (k₀ : ℝ) < t - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hk₀ : k₀ ≤ l := Int.ceil_le.2 (by push_cast; linarith)
  refine ⟨max (-l) k₀, ?_, ?_⟩
  · rw [abs_le]; constructor <;> omega
  · rcases le_total (-(l : ℤ)) k₀ with hk | hk
    · rw [max_eq_right hk, abs_le]; constructor <;> linarith
    · rw [max_eq_left hk, abs_le]
      have : (k₀ : ℝ) ≤ -l := by exact_mod_cast hk
      push_cast
      constructor <;> linarith

namespace Contracted.Grid

open WilsonLoop

variable {g : Grid}

/-! ### `X^{∼l}` on upstream's grids -/

/-- On the cubes of a grid of `CoreLean`, `Cubes.enlarge` is upstream's `tilde`. -/
theorem enlarge_eq_tilde (X : Finset g.Idx) : Cubes.enlarge X = tilde X :=
  Cubes.enlarge_eq_tilde (m := g.n) X

/-- `X^{∼l}` is the `l`-fold `tilde`. -/
theorem enlargeIter_eq_tilde_iterate (l : ℕ) (X : Finset g.Idx) :
    Cubes.enlargeIter l X = (tilde (g := g))^[l] X := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Cubes.enlargeIter_succ, ih, enlarge_eq_tilde, Function.iterate_succ_apply']

/-! ### Distances of cubes within distance `r` -/

/-- The centres of cubes within distance `r` are within `ra` (the sibling of
`dist_centre_le_of_touch`). -/
theorem dist_centre_le_of_near {r : ℕ} {c c' : g.Idx} (h : Cubes.Near r c c') :
    dist (g.centre c) (g.centre c') ≤ r * g.a := by
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 h
  rw [centre_add_int, centre, dist_comm]
  refine (dist_proj_le _ _).trans ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  refine norm_le_of_coord (by have := g.ha; positivity) fun ν ↦ ?_
  rw [abs_mul, abs_of_pos g.ha, mul_comm]
  have : |(δ ν : ℝ)| ≤ r := by exact_mod_cast hδ ν
  exact mul_le_mul_of_nonneg_right this g.ha.le

/-- Cubes whose centres are at a distance `< (r + 1) a` are within distance `r` (the sibling of
`touch_of_dist_lt`). -/
theorem near_of_dist_centre_lt {r : ℕ} {c c' : g.Idx}
    (h : dist (g.centre c) (g.centre c') < (r + 1) * g.a) : Cubes.Near r c c' :=
  Cubes.near_iff'.2 fun ν ↦ by
    obtain ⟨j, hj, e⟩ := coord_close (g := g) (u := c' ν) (w := c ν)
      ((dist_le_pi_dist _ _ ν).trans_lt h)
    rw [e]
    refine (cd_intCast_le j).trans ?_
    have : |j| < r + 1 := by exact_mod_cast hj
    rw [Int.abs_eq_natAbs] at this
    omega

/-- A point within `(l + 1/2) a` of the centre of a cube `c` in every coordinate lies in a cube
within distance `l` of `c`. -/
theorem exists_near_proj_mem_cube {l : ℕ} {c : g.Idx} {z : Fin 4 → ℝ}
    (hz : ∀ ν, |z ν - g.lift c ν| ≤ (l + 1 / 2) * g.a) :
    ∃ c', Cubes.Near l c c' ∧ proj g.s g.N z ∈ g.cube c' := by
  have ha := g.ha
  have := fun ν ↦ exists_int_abs_le_abs_sub_le (t := (z ν - g.lift c ν) / g.a) (l := l) (by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; exact hz ν)
  choose k hk hzk using this
  refine ⟨c + fun ν ↦ (k ν : ZMod g.n), Cubes.near_iff_exists_int.2 ⟨k, hk, rfl⟩, ?_⟩
  rw [cube, centre_add_int]
  refine proj_mem_closedBall (norm_le_of_coord (by positivity) fun ν ↦ ?_)
  have h := hzk ν
  rw [show (z ν - g.lift c ν) / g.a - k ν = (z ν - (g.lift c ν + g.a * k ν)) / g.a by
    field_simp; ring, abs_div, abs_of_pos ha, div_le_iff₀ ha] at h
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith

/-- **The path of the third property** (Core, the proof of `lem:contracted-geometry`(iii)): a point
`x` of a cube `q` is joined to a point of a cube `q'` within distance `l` of `q` by a segment of
Euclidean length at most `2la` which lies in the cubes within distance `l` of `q`.  (The Core's
path has `m ≤ l` segments, one in each cube of a chain from `q` to `q'`.) -/
theorem exists_seg_near {l : ℕ} {q q' : g.Idx} (hqq' : Cubes.Near l q q') {x : g.T}
    (hx : x ∈ g.cube q) :
    ∃ σ : Seg, x ∈ segSet g.s g.N σ ∧ (segSet g.s g.N σ ∩ g.cube q').Nonempty ∧
      segSet g.s g.N σ ⊆ g.cubes (Cubes.enlargeIter l {q}) ∧ eu σ.2 ≤ 2 * l * g.a := by
  have ha := g.ha
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 hqq'
  obtain ⟨x', rfl, hx'⟩ := lift_of_mem_cube hx
  have hx'ν : ∀ ν, |x' ν - g.lift q ν| ≤ g.a / 2 := fun ν ↦ by
    simpa using (norm_le_pi_norm (x' - g.lift q) ν).trans hx'
  -- `y'` is the point of `q'` nearest to `x'`, coordinate by coordinate
  set e : Fin 4 → ℝ := fun ν ↦ g.a * δ ν
  set y' : Fin 4 → ℝ := fun ν ↦
    max (g.lift q ν + e ν - g.a / 2) (min (g.lift q ν + e ν + g.a / 2) (x' ν))
  have he : ∀ ν, |e ν| ≤ l * g.a := fun ν ↦ by
    have : |(δ ν : ℝ)| ≤ l := by exact_mod_cast hδ ν
    simp only [e, abs_mul, abs_of_pos ha]
    nlinarith
  have hy'q' : ∀ ν, |y' ν - (g.lift q ν + e ν)| ≤ g.a / 2 := fun ν ↦ by
    have := le_max_left (g.lift q ν + e ν - g.a / 2) (min (g.lift q ν + e ν + g.a / 2) (x' ν))
    have := max_le (by linarith) (min_le_left _ (x' ν)) (c := g.lift q ν + e ν + g.a / 2)
      (a := g.lift q ν + e ν - g.a / 2)
    rw [abs_le]; constructor <;> linarith
  have hy'x' : ∀ ν, |y' ν - x' ν| ≤ l * g.a := fun ν ↦ by
    have h1 := abs_le.1 (hx'ν ν)
    have h2 := neg_abs_le (e ν)
    have h3 := le_abs_self (e ν)
    have hlo : x' ν - |e ν| ≤ y' ν := (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
    have hhi : y' ν ≤ x' ν + |e ν| := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (he ν)
  refine ⟨(x', y' - x'), start_mem_segSet _, ⟨proj g.s g.N y', end_mem_segSet _ _, ?_⟩, ?_, ?_⟩
  · rw [cube, centre_add_int]
    exact proj_mem_closedBall (norm_le_of_coord (by positivity) hy'q')
  · rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
    obtain ⟨c', hc', hz⟩ := exists_near_proj_mem_cube (l := l) (c := q)
      (z := x' + θ • (y' - x')) fun ν ↦ by
        have hx₁ : |x' ν - g.lift q ν| ≤ (l + 1 / 2) * g.a := (hx'ν ν).trans (by nlinarith)
        have hy₁ : |y' ν - g.lift q ν| ≤ (l + 1 / 2) * g.a := by
          calc |y' ν - g.lift q ν| ≤ |y' ν - (g.lift q ν + e ν)| + |e ν| := by
                simpa using abs_sub_le (y' ν) (g.lift q ν + e ν) (g.lift q ν)
            _ ≤ (l + 1 / 2) * g.a := by linarith [hy'q' ν, he ν]
        have := convex_coord hx₁ hy₁ h0 h1
        convert this using 2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
    exact mem_iUnion₂.2 ⟨c', Cubes.mem_enlargeIter.2 ⟨q, Finset.mem_singleton_self q, hc'⟩, hz⟩
  · refine eu_le_of_sq (by positivity) ?_
    simp only [Pi.sub_apply]
    rw [Fin.sum_univ_four]
    nlinarith [sq_le_of_abs (hy'x' 0), sq_le_of_abs (hy'x' 1), sq_le_of_abs (hy'x' 2),
      sq_le_of_abs (hy'x' 3)]

/-! ### Counting -/

/-- **The `81`-cube count**: if the point `x c` attached to each cube `c ∈ I` lies within `ρ` of
its centre, and `r + ρ < 3a/2`, at most `81` of the balls of radius `r` about the points `x c`
contain a given point. -/
theorem card_filter_dist_le {I : Finset g.Idx} {x : g.Idx → g.T} {ρ r : ℝ}
    (hx : ∀ c ∈ I, dist (x c) (g.centre c) ≤ ρ) (hR : r + ρ < 3 * g.a / 2) (p : g.T) :
    (I.filter fun c ↦ dist p (x c) ≤ r).card ≤ 81 := by
  refine (Finset.card_le_card fun c hc ↦ ?_).trans (card_near_le (g := g) p hR)
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  calc dist (g.centre c) p ≤ dist (x c) (g.centre c) + dist p (x c) := by
        rw [dist_comm (x c), dist_comm p]; exact dist_triangle _ _ _
    _ ≤ r + ρ := by linarith [hx c hc.1, hc.2]

/-- **Counting the points of a connected family** (the absolute form of `count_mass`): if the
union `G` of a family of segments is preconnected, the points `x i ∈ G`, `i ∈ I`, satisfy
`#I · r ≤ m (r + |G|)` when at most `m` of the balls of radius `r` about them contain a given
point.  The balls about the points within `r` of one of them are counted directly (the Core's
additional arc, in the proof of `lem:contracted-geometry`(iii)), the others by `count_mass`. -/
theorem count_mass_of_isPreconnected {S : Finset Seg}
    (hconn : IsPreconnected (⋃ σ ∈ S, segSet g.s g.N σ)) {ι : Type*} (I : Finset ι) (x : ι → g.T)
    (hx : ∀ i ∈ I, x i ∈ ⋃ σ ∈ S, segSet g.s g.N σ) {r : ℝ} (hr : 0 ≤ r) {m : ℕ}
    (hm : ∀ p : g.T, (I.filter fun i ↦ dist p (x i) ≤ r).card ≤ m) :
    (I.card : ℝ) * r ≤ m * (r + ∑ σ ∈ S, lenOut g.s g.N ∅ σ) := by
  classical
  have hsum : 0 ≤ ∑ σ ∈ S, lenOut g.s g.N ∅ σ := Finset.sum_nonneg fun σ _ ↦ lenOut_nonneg _ σ
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  set x₀ := x i₀
  set near := I.filter fun i ↦ dist x₀ (x i) ≤ r
  set far := I.filter fun i ↦ ¬ dist x₀ (x i) ≤ r
  have hnear : (near.card : ℝ) ≤ m := by exact_mod_cast hm x₀
  have hconn' : IsPreconnected ((⋃ σ ∈ S, segSet g.s g.N σ) ∪ {x₀}) := by
    rwa [union_singleton, insert_eq_of_mem (hx i₀ hi₀)]
  have hfar := count_mass isClosed_singleton (singleton_nonempty x₀) hconn' far x
    (fun i hi ↦ hx i (Finset.mem_filter.1 hi).1) hr
    (fun i hi z hz ↦ by rw [mem_singleton_iff.1 hz]; exact not_le.1 (Finset.mem_filter.1 hi).2)
    (m := m) fun p ↦ (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ I))).trans (hm p)
  have hout : ∑ σ ∈ S, lenOut g.s g.N {x₀} σ ≤ ∑ σ ∈ S, lenOut g.s g.N ∅ σ :=
    Finset.sum_le_sum fun σ _ ↦ lenOut_anti (empty_subset _) σ
  have hcard : (I.card : ℝ) = near.card + far.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [hcard, add_mul, mul_add]
  nlinarith

/-- **Passing to the infimum** in `eq:contracted-size`: a bound `B ≤ A · cost(S) + C` for every
admissible family `S`, `A ≥ 0`, gives `B ≤ A · a d(X; D) + C`. -/
theorem le_mul_a_mul_d_add {X D : Finset g.Idx} (hne : ∃ S, g.Adm X D S) {A B C : ℝ}
    (hA : 0 ≤ A) (h : ∀ S, g.Adm X D S → B ≤ A * g.cost D S + C) :
    B ≤ A * (g.a * g.d X D) + C := by
  rcases hA.eq_or_lt with rfl | hA
  · obtain ⟨S, hS⟩ := hne
    simpa using h S hS
  · have := le_a_mul_d hne (B := (B - C) / A) fun S hS ↦ by
      rw [div_le_iff₀' hA]; linarith [h S hS]
    rw [div_le_iff₀' hA] at this
    linarith

/-! ### The coarser grid -/

variable {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

/-- **`Z'_{l+1}` is upstream's `prime` of `Z^{∼l}`**; in particular `Z'_1 = Z'`. -/
theorem image_K_enlargeIter_succ (l : ℕ) (X : Finset g.Idx) :
    (Cubes.enlargeIter (l + 1) X).image (K hn) = prime hn (Cubes.enlargeIter l X) := by
  rw [Cubes.enlargeIter_succ, enlarge_eq_tilde, prime]

/-- The cubes of a union lie in the coarse cubes which contain them (the sibling of
`cubes_subset_prime`). -/
theorem cubes_subset_cubes_image_K (Y : Finset g.Idx) :
    g.cubes Y ⊆ (coarse g h n' hn).cubes (Y.image (K hn)) := fun x hx ↦ by
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨K hn c, Finset.mem_image_of_mem _ hc, cube_subset_coarse c hxc⟩

/-- **Fine cubes within distance `L = 2h + 1` lie in coarse cubes which touch.** -/
theorem touch_K_of_near {c c' : g.Idx} (hcc' : Cubes.Near (2 * h + 1) c c') :
    Touch (K hn c) (K hn c') := by
  obtain ⟨δ, hδ, rfl⟩ := Cubes.near_iff_exists_int.1 hcc'
  intro ν
  set v : ℤ := ((c ν).val : ℤ)
  have hv : (v : ZMod g.n) = c ν := by simp [v]
  have hK1 : K hn c ν = ((Kz h v : ℤ) : ZMod n') := K_int hv
  have hK2 : K hn (c + fun μ ↦ (δ μ : ZMod g.n)) ν = ((Kz h (v + δ ν) : ℤ) : ZMod n') :=
    K_int (by push_cast; rw [hv]; rfl)
  have hclose := abs_le.1 (Kz_close (h := h) v (δ ν) (by exact_mod_cast hδ ν))
  rw [hK2, hK1, ← Int.cast_sub]
  rcases (by omega : Kz h (v + δ ν) - Kz h v = -1 ∨ Kz h (v + δ ν) - Kz h v = 0 ∨
    Kz h (v + δ ν) - Kz h v = 1) with e | e | e <;> rw [e] <;> simp

/-- The points of a fine cube `q` are within `La/2 + la` of the centre of the coarse cube of a
fine cube within distance `l` of `q` (the sibling of `dist_coarse_centre_le`). -/
theorem dist_coarse_centre_le_of_near {l : ℕ} {q c : g.Idx} (hqc : Cubes.Near l q c) {x : g.T}
    (hx : x ∈ g.cube q) :
    dist x ((coarse g h n' hn).centre (K hn c)) ≤ ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a := by
  have h1 := Metric.mem_closedBall.1 hx
  have h2 := dist_centre_le_of_near hqc
  have h3 := centre_close (hn := hn) c
  calc dist x ((coarse g h n' hn).centre (K hn c))
      ≤ dist x (g.centre q) + dist (g.centre q) (g.centre c) +
        dist (g.centre c) ((coarse g h n' hn).centre (K hn c)) := dist_triangle4 _ _ _ _
    _ ≤ g.a / 2 + l * g.a + h * g.a := by linarith
    _ = ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a := by push_cast; ring

/-- **The first property** (Core, the proof of `lem:contracted-geometry`(iii)): if the coarse cube
of a fine cube `c` within distance `l` of a fine cube `q` touches no cube of `D'_l`, the points
of `q` are at a distance of at least `La` from `D` (the sibling of `far_of_not_touch_prime`). -/
theorem far_of_forall_not_touch_K {l : ℕ} {D : Finset g.Idx} {q c : g.Idx}
    (hqc : Cubes.Near l q c)
    (hQ : ∀ C ∈ (Cubes.enlargeIter l D).image (K hn), ¬ Touch C (K hn c)) {x z : g.T}
    (hx : x ∈ g.cube q) (hz : z ∈ g.cubes D) :
    ((2 * h + 1 : ℕ) : ℝ) * g.a ≤ dist x z := by
  by_contra! hlt
  obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz
  have hdc : Cubes.Near (l + (2 * h + 1)) d c := near_of_dist_centre_lt <| by
    have h1 := Metric.mem_closedBall.1 hzd
    have h2 := Metric.mem_closedBall.1 hx
    have h3 := dist_centre_le_of_near hqc
    have h4 := dist_triangle4 (g.centre d) z x (g.centre q)
    have h5 := dist_triangle (g.centre d) (g.centre q) (g.centre c)
    rw [dist_comm] at h1
    rw [dist_comm z x] at h4
    push_cast at hlt ⊢
    linarith
  obtain ⟨d', hdd', hd'c⟩ := hdc.exists_mid
  exact hQ _ (Finset.mem_image_of_mem _ (Cubes.mem_enlargeIter.2 ⟨d, hd, hdd'⟩))
    (touch_K_of_near hd'c)

/-- **The second property** (Core, the proof of `lem:contracted-geometry`(iii)): every point of
`D'_l` is joined to `D` inside `D'_l`, by its coarse cube and the cubes within distance `l` of a
cube of `D`.  So a set `A` which is connected together with `D` is connected together with
`D'_l`. -/
theorem isPreconnected_union_cubes_image_K {l : ℕ} {D : Finset g.Idx} {A : Set g.T}
    (hA : IsPreconnected (A ∪ g.cubes D)) :
    IsPreconnected (A ∪ (coarse g h n' hn).cubes ((Cubes.enlargeIter l D).image (K hn))) := by
  classical
  set gc := coarse g h n' hn
  have hdata : ∀ e, ∃ d, e ∈ Cubes.enlargeIter l D → d ∈ D ∧ Cubes.Near l d e := fun e ↦ by
    by_cases he : e ∈ Cubes.enlargeIter l D
    · obtain ⟨d, hd, hde⟩ := Cubes.mem_enlargeIter.1 he
      exact ⟨d, fun _ ↦ ⟨hd, hde⟩⟩
    · exact ⟨e, fun h' ↦ absurd h' he⟩
  choose dF hdF using hdata
  set B : g.Idx → Set g.T := fun e ↦ gc.cube (K hn e) ∪ g.cubes (Cubes.enlargeIter l {dF e})
  have hsub : ∀ e ∈ Cubes.enlargeIter l D, g.cubes (Cubes.enlargeIter l {dF e}) ⊆
      gc.cubes ((Cubes.enlargeIter l D).image (K hn)) := fun e he ↦
    (cubes_mono (Cubes.enlargeIter_mono (Finset.singleton_subset_iff.2 (hdF e he).1) l)).trans
      (cubes_subset_cubes_image_K _)
  have hD : g.cubes D ⊆ gc.cubes ((Cubes.enlargeIter l D).image (K hn)) :=
    (cubes_mono (Cubes.subset_enlargeIter l D)).trans (cubes_subset_cubes_image_K _)
  have hhub := isPreconnected_hub hA (Cubes.enlargeIter l D) B (fun e he ↦ by
      refine (isPreconnected_cube _).union (g.centre e) (cube_subset_coarse e (centre_mem_cube e))
        (cube_subset_cubes (Cubes.mem_enlargeIter.2 ⟨dF e, Finset.mem_singleton_self _,
          (hdF e he).2⟩) (centre_mem_cube e)) ?_
      exact Conn.isPreconnected (g := g) ((Cubes.isConn_singleton (dF e)).enlargeIter l))
    fun e he ↦ ⟨g.centre (dF e), Or.inr (cube_subset_cubes
      (Cubes.subset_enlargeIter l _ (Finset.mem_singleton_self _)) (centre_mem_cube _)),
      Or.inr (cube_subset_cubes (hdF e he).1 (centre_mem_cube _))⟩
  convert hhub using 1
  refine Subset.antisymm (union_subset (subset_union_left.trans subset_union_left) fun x hx ↦ ?_)
    (union_subset (union_subset (subset_union_left) (hD.trans subset_union_right)) ?_)
  · obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
    exact Or.inr (mem_iUnion₂.2 ⟨e, he, Or.inl hxQ⟩)
  · refine iUnion₂_subset fun e he ↦ union_subset ?_ ((hsub e he).trans subset_union_right)
    exact (cube_subset_cubes (Finset.mem_image_of_mem _ he)).trans subset_union_right

/-- **The paths of the third property** for an admissible family: for a cube `Q` of `Z'_l` there
are cubes `q ∈ Z` and `c` within distance `l` of `q` with `K(c) = Q`, a point `x` of the family
in `q`, within `La/2 + la` of the centre of `Q`, and a segment of length at most `2la` in `Z'_l`
from `x` to a point of `Q`. -/
theorem exists_seg_of_mem_image_K {l : ℕ} {Z : Finset g.Idx} {S : Finset Seg}
    (hS : ∀ c ∈ Z, ∃ σ ∈ S, (segSet g.s g.N σ ∩ g.cube c).Nonempty) {Q : (coarse g h n' hn).Idx}
    (hQ : Q ∈ (Cubes.enlargeIter l Z).image (K hn)) :
    ∃ (q c : g.Idx) (x : g.T) (σ : Seg), Cubes.Near l q c ∧ K hn c = Q ∧
      x ∈ ⋃ σ ∈ S, segSet g.s g.N σ ∧ x ∈ g.cube q ∧
      dist x ((coarse g h n' hn).centre Q) ≤ ((2 * h + 1 : ℕ) : ℝ) * g.a / 2 + l * g.a ∧
      x ∈ segSet g.s g.N σ ∧ (segSet g.s g.N σ ∩ (coarse g h n' hn).cube Q).Nonempty ∧
      segSet g.s g.N σ ⊆ (coarse g h n' hn).cubes ((Cubes.enlargeIter l Z).image (K hn)) ∧
      eu σ.2 ≤ 2 * l * g.a := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨q, hq, hqc⟩ := Cubes.mem_enlargeIter.1 hc
  obtain ⟨σ₀, hσ₀, x, hxσ₀, hxq⟩ := hS q hq
  obtain ⟨σ, hxσ, ⟨y, hyσ, hyc⟩, hσl, hσ⟩ := exists_seg_near hqc hxq
  refine ⟨q, c, x, σ, hqc, rfl, mem_iUnion₂.2 ⟨σ₀, hσ₀, hxσ₀⟩, hxq,
    dist_coarse_centre_le_of_near hqc hxq, hxσ, ⟨y, hyσ, cube_subset_coarse c hyc⟩, ?_, hσ⟩
  exact hσl.trans ((cubes_mono (Cubes.enlargeIter_mono (Finset.singleton_subset_iff.2 hq) l)).trans
    (cubes_subset_cubes_image_K _))

/-! ### (iii) for `l` layers -/

/-- **`lem:contracted-geometry`(iii) for `l` layers, the absolute form**: for `2l < L = 2h + 1`
and a connected union `Z` of fine cubes, `Z'_l`, the union of the coarse cubes which contain a
cube of `Z^{∼l}`, satisfies `L d'(Z'_l) ≤ (1 + 324 l / L) d(Z) + 162 l`.  The Core states it for
`1 ≤ l`; the proof gives it for `l = 0` as well. -/
theorem contracted_iii_iterate_abs {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z : Finset g.Idx}
    (hZ : g.Conn Z) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn)) ∅ ≤
      (1 + 324 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + 162 * l := by
  classical
  have ha := g.ha
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := by positivity
  have hlL' : 2 * (l : ℝ) < L := by rw [hLdef]; exact_mod_cast hlL
  set gc := coarse g h n' hn
  have hgca : gc.a = L * g.a := rfl
  set Z' := (Cubes.enlargeIter l Z).image (K hn) with hZ'
  -- the bound for one admissible family
  have hkey : ∀ S, g.Adm Z ∅ S →
      gc.a * gc.d Z' ∅ ≤ (1 + 324 * l / L) * g.cost ∅ S + 162 * l * g.a := by
    intro S hS
    set G := ⋃ σ ∈ S, segSet g.s g.N σ
    have hG : IsPreconnected G := by simpa [cubes_empty] using hS.2.2
    have hpath := fun Q ↦ exists_seg_of_mem_image_K (hn := hn) (l := l) hS.2.1 (Q := Q)
    choose! qF cF xF σF hP using hpath
    set S' := S ∪ Z'.image σF
    have hAdm : gc.Adm Z' ∅ S' := by
      refine ⟨fun σ hσ ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.1 hσ with hσ | hσ
        · exact (hS.1 σ hσ).trans ((cubes_mono (Cubes.subset_enlargeIter l Z)).trans
            (cubes_subset_cubes_image_K _))
        · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
          exact (hP Q hQ).2.2.2.2.2.2.2.1
      · exact ⟨σF Q, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ),
          (hP Q hQ).2.2.2.2.2.2.1⟩
      · rw [cubes_empty, union_empty, Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
        exact isPreconnected_hub hG Z' _ (fun Q _ ↦ isPreconnected_segSet' _)
          fun Q hQ ↦ ⟨xF Q, (hP Q hQ).2.2.2.2.2.1, (hP Q hQ).2.2.1⟩
    -- the number of the cubes of `Z'`
    have hcount : (Z'.card : ℝ) * (L * g.a / 2) ≤ (81 : ℕ) * (L * g.a / 2 + g.cost ∅ S) := by
      rw [cost, cubes_empty]
      refine count_mass_of_isPreconnected hG Z' xF (fun Q hQ ↦ (hP Q hQ).2.2.1) (by positivity)
        (card_filter_dist_le (g := gc) (ρ := L * g.a / 2 + l * g.a)
          (fun Q hQ ↦ (hP Q hQ).2.2.2.2.1) ?_)
      rw [hgca]
      nlinarith
    -- the cost
    have hcost : gc.cost ∅ S' ≤ g.cost ∅ S + 2 * l * g.a * Z'.card := by
      have hl0 : ∀ σ, 0 ≤ lenOut g.s g.N ∅ σ := fun σ ↦ lenOut_nonneg _ σ
      simp only [cost, cubes_empty]
      refine (sum_union_le' _ _ hl0).trans (add_le_add le_rfl ((sum_image_le' _ _ hl0).trans ?_))
      refine (Finset.sum_le_sum fun Q hQ ↦
        (lenOut_le_eu _ _).trans (hP Q hQ).2.2.2.2.2.2.2.2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hpaths : 2 * l * g.a * Z'.card ≤ 324 * l / L * g.cost ∅ S + 162 * l * g.a := by
      rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hL0]
      push_cast at hcount
      nlinarith
    linarith [a_mul_d_le hAdm]
  have := le_mul_a_mul_d_add (exists_adm hZ (Finset.empty_subset _)) (by positivity) hkey
  rw [hgca] at this
  refine le_of_mul_le_mul_right ?_ ha
  linarith

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form, with `324`**: for
`2l < L = 2h + 1`, a connected union `Z` of fine cubes and a nonempty union `D ⊆ Z` of cubes,
`L d'(Z'_l; D'_l) ≤ (1 + 324 l / L) d(Z; D)`.  The Core's constant is `486`
(`contracted_iii_iterate`). -/
theorem contracted_iii_iterate_sharp {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z D : Finset g.Idx}
    (hZ : g.Conn Z) (hDZ : D ⊆ Z) (hD : D.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn))
        ((Cubes.enlargeIter l D).image (K hn)) ≤
      (1 + 324 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z D := by
  classical
  have ha := g.ha
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLdef
  have hL0 : 0 < L := by positivity
  have hlL' : 2 * (l : ℝ) < L := by rw [hLdef]; exact_mod_cast hlL
  set gc := coarse g h n' hn
  have hgca : gc.a = L * g.a := rfl
  set Z' := (Cubes.enlargeIter l Z).image (K hn) with hZ'
  set D' := (Cubes.enlargeIter l D).image (K hn) with hD'
  have hDD' : g.cubes D ⊆ gc.cubes D' :=
    (cubes_mono (Cubes.subset_enlargeIter l D)).trans (cubes_subset_cubes_image_K _)
  -- the bound for one admissible family
  have hkey : ∀ S, g.Adm Z D S → gc.a * gc.d Z' D' ≤ (1 + 324 * l / L) * g.cost D S + 0 := by
    intro S hS
    set G := ⋃ σ ∈ S, segSet g.s g.N σ
    have hpath := fun Q ↦ exists_seg_of_mem_image_K (hn := hn) (l := l) hS.2.1 (Q := Q)
    choose! qF cF xF σF hP using hpath
    -- the cubes of `Z'` which touch `D'`, with a common point, and the others
    set near : gc.Idx → Prop := fun Q ↦ ∃ C ∈ D', Touch C Q
    set Zn := Z'.filter near
    set Zf := Z'.filter fun Q ↦ ¬ near Q
    have hpn : ∀ Q : gc.Idx, ∃ p : g.T, near Q → p ∈ gc.cube Q ∧ p ∈ gc.cubes D' := fun Q ↦ by
      by_cases hQ : near Q
      · obtain ⟨C, hC, hCQ⟩ := hQ
        obtain ⟨p, hp1, hp2⟩ := touch_inter hCQ
        exact ⟨p, fun _ ↦ ⟨hp2, mem_iUnion₂.2 ⟨C, hC, hp1⟩⟩⟩
      · exact ⟨gc.centre Q, fun h' ↦ absurd h' hQ⟩
    choose pF hpF using hpn
    have hpt : ∀ Q, segSet gc.s gc.N (g.ptOf (pF Q)) = {pF Q} := fun Q ↦ segSet_ptOf (pF Q)
    set S' := S ∪ Zn.image (fun Q ↦ g.ptOf (pF Q)) ∪ Zf.image σF
    have hAdm : gc.Adm Z' D' S' := by
      refine ⟨fun σ hσ ↦ ?_, fun Q hQ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.1 hσ with hσ | hσ
        · rcases Finset.mem_union.1 hσ with hσ | hσ
          · exact (hS.1 σ hσ).trans ((cubes_mono (Cubes.subset_enlargeIter l Z)).trans
              (cubes_subset_cubes_image_K _))
          · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
            rw [hpt, singleton_subset_iff]
            exact mem_iUnion₂.2 ⟨Q, (Finset.mem_filter.1 hQ).1,
              (hpF Q (Finset.mem_filter.1 hQ).2).1⟩
        · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
          exact (hP Q (Finset.mem_filter.1 hQ).1).2.2.2.2.2.2.2.1
      · by_cases hn' : near Q
        · refine ⟨g.ptOf (pF Q), Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hQ, hn'⟩))), pF Q, ?_,
            (hpF Q hn').1⟩
          rw [hpt]
          rfl
        · exact ⟨σF Q, Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨hQ, hn'⟩)), (hP Q hQ).2.2.2.2.2.2.1⟩
      · have h1 : IsPreconnected (G ∪ gc.cubes D') := isPreconnected_union_cubes_image_K hS.2.2
        have h2 := isPreconnected_hub h1 Zf (fun Q ↦ segSet g.s g.N (σF Q))
          (fun Q _ ↦ isPreconnected_segSet' _) fun Q hQ ↦
            ⟨xF Q, (hP Q (Finset.mem_filter.1 hQ).1).2.2.2.2.2.1,
              Or.inl (hP Q (Finset.mem_filter.1 hQ).1).2.2.1⟩
        have hP' : (⋃ Q ∈ Zn, segSet gc.s gc.N (g.ptOf (pF Q))) ⊆ gc.cubes D' :=
          iUnion₂_subset fun Q hQ ↦ by
            rw [hpt, singleton_subset_iff]
            exact (hpF Q (Finset.mem_filter.1 hQ).2).2
        convert h2 using 1
        rw [Finset.set_biUnion_union, Finset.set_biUnion_union, Finset.set_biUnion_finset_image,
          Finset.set_biUnion_finset_image]
        ext y
        constructor
        · rintro (((hy | hy) | hy) | hy)
          exacts [Or.inl (Or.inl hy), Or.inl (Or.inr (hP' hy)), Or.inr hy, Or.inl (Or.inr hy)]
        · rintro ((hy | hy) | hy)
          exacts [Or.inl (Or.inl (Or.inl hy)), Or.inr hy, Or.inl (Or.inr hy)]
    -- the number of the cubes far from `D'`
    have hcount : (Zf.card : ℝ) * (L * g.a / 2) ≤ (81 : ℕ) * g.cost D S := by
      refine count_mass (isClosed_cubes D)
        ⟨g.centre hD.choose, mem_iUnion₂.2 ⟨_, hD.choose_spec, centre_mem_cube _⟩⟩ hS.2.2 Zf xF
        (fun Q hQ ↦ (hP Q (Finset.mem_filter.1 hQ).1).2.2.1) (by positivity) (fun Q hQ z hz ↦ ?_)
        (card_filter_dist_le (g := gc) (ρ := L * g.a / 2 + l * g.a)
          (fun Q hQ ↦ (hP Q (Finset.mem_filter.1 hQ).1).2.2.2.2.1) ?_)
      · obtain ⟨hQ, hfar⟩ := Finset.mem_filter.1 hQ
        obtain ⟨hqc, hK, -, hxq, -⟩ := hP Q hQ
        have := far_of_forall_not_touch_K hqc (fun C hC hCt ↦ hfar ⟨C, hC, hK ▸ hCt⟩) hxq hz
        rw [← hLdef] at this
        rw [dist_comm]
        linarith [mul_pos hL0 ha]
      · rw [hgca]
        nlinarith
    -- the cost
    have hl0 : ∀ σ, 0 ≤ lenOut g.s g.N (gc.cubes D') σ := fun σ ↦ lenOut_nonneg _ σ
    have hcost : gc.cost D' S' ≤ g.cost D S + 2 * l * g.a * Zf.card := by
      have h1 : ∑ σ ∈ S, lenOut g.s g.N (gc.cubes D') σ ≤ g.cost D S :=
        Finset.sum_le_sum fun σ _ ↦ lenOut_anti hDD' σ
      have h2 : ∑ σ ∈ Zn.image (fun Q ↦ g.ptOf (pF Q)), lenOut g.s g.N (gc.cubes D') σ = 0 :=
        Finset.sum_eq_zero fun σ hσ ↦ by
          obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hσ
          exact lenOut_ptOf _ _
      have h3 : ∑ σ ∈ Zf.image σF, lenOut g.s g.N (gc.cubes D') σ ≤ 2 * l * g.a * Zf.card := by
        refine (sum_image_le' _ _ hl0).trans ((Finset.sum_le_sum fun Q hQ ↦ (lenOut_le_eu _ _).trans
          (hP Q (Finset.mem_filter.1 hQ).1).2.2.2.2.2.2.2.2).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine (sum_union_le' _ _ hl0).trans ?_
      linarith [sum_union_le' S (Zn.image fun Q ↦ g.ptOf (pF Q)) hl0]
    have hpaths : 2 * l * g.a * Zf.card ≤ 324 * l / L * g.cost D S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
      push_cast at hcount
      nlinarith
    linarith [a_mul_d_le hAdm]
  have := le_mul_a_mul_d_add (exists_adm hZ hDZ) (by positivity) hkey
  rw [hgca] at this
  refine le_of_mul_le_mul_right ?_ ha
  linarith

/-- **`lem:contracted-geometry`(iii) for `l` layers, the relative form**: for `2l < L = 2h + 1`,
a connected union `Z` of fine cubes and a nonempty union `D ⊆ Z` of cubes,
`L d'(Z'_l; D'_l) ≤ (1 + 486 l / L) d(Z; D)`.  For `l = 1` it is upstream's `contracted_iii`
(`image_K_enlargeIter_succ`). -/
theorem contracted_iii_iterate {l : ℕ} (hlL : 2 * l < 2 * h + 1) {Z D : Finset g.Idx}
    (hZ : g.Conn Z) (hDZ : D ⊆ Z) (hD : D.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d ((Cubes.enlargeIter l Z).image (K hn))
        ((Cubes.enlargeIter l D).image (K hn)) ≤
      (1 + 486 * l / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z D := by
  refine (contracted_iii_iterate_sharp hlL hZ hDZ hD).trans (mul_le_mul_of_nonneg_right ?_
    (d_nonneg Z D))
  gcongr
  norm_num

end Contracted.Grid

end CoreLean
