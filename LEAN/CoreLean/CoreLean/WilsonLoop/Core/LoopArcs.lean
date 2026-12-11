import CoreLean.WilsonLoop.Proof.Refine

/-!
# The arcs of a loop between its intervals

The data of the words of [WL] Section `sec:dressed-loops`: an *arc* of a loop is a set of
consecutive bonds of it, and the intervals of the insertions on a loop are pairwise disjoint arcs;
along the loop they alternate with the *arcs outside the intervals*, whose transports enter the
word.  For `k` intervals, read in the order of the loop from a bond of it, a loop `γ` is the
concatenation

  `J_0 I_1 J_1 I_2 ⋯ I_k J_k`

of `k + 1` arcs `J_j` outside the intervals and the `k` intervals `I_j`
(`CoreLean.WilsonLoop.ArcSplitting`).  The reading may begin at any bond of the loop: the cyclic
rotation of the loop which begins there is the concatenation, so an interval may contain the base
point of the loop, and `J_k J_0` is then the arc outside the intervals through the bond
`start`.  The parallel transport along
the loop, read from that bond, is the ordered product of the transports along the pieces
(`CoreLean.WilsonLoop.ArcSplitting.hol_rotate`), and the character of the transport does not
depend on the bond at which the reading begins (`CoreLean.WilsonLoop.Irrep.character_hol_rotate`).

## Main definitions

* `CoreLean.WilsonLoop.ArcSplitting γ k`: a splitting of the cyclic path `γ`, read from its bond
  number `start`, into `k` intervals and the `k + 1` arcs between them.
* `CoreLean.WilsonLoop.ArcSplitting.whole`: the splitting without intervals, read from the first
  bond: the one arc is the whole path.
* `CoreLean.WilsonLoop.ArcSplitting.pieces`: the pieces `J_0, I_1 J_1, …, I_k J_k`, whose
  concatenation is the path read from `start`.

## Main statements

* `CoreLean.WilsonLoop.ArcSplitting.length_add_sum`: the lengths of the pieces add up to the
  length of the path.
* `CoreLean.WilsonLoop.ArcSplitting.arc_infix`, `CoreLean.WilsonLoop.ArcSplitting.interval_infix`:
  the pieces are arcs, that is, consecutive bonds, of the path read from `start`.
* `CoreLean.WilsonLoop.ArcSplitting.pairwise_disjoint_pieces`: on a path which does not repeat a
  bond, the pieces `J_0, I_1 J_1, …, I_k J_k` are pairwise disjoint; hence the intervals are
  pairwise disjoint (`CoreLean.WilsonLoop.ArcSplitting.disjoint_interval`, [WL]
  `sec:dressed-loops`(a)), and so are the arcs outside them, and each arc and each interval.
* `CoreLean.WilsonLoop.Loop.nodup_refinePath_bonds`: a loop read on a finer lattice does not
  repeat a bond, so the above holds for the splittings of the loops
  (`CoreLean.WilsonLoop.ArcSplitting.disjoint_interval_refinePath`).
* `CoreLean.WilsonLoop.GField.hol_flatten`: the transport along a concatenation of paths is the
  product of the transports.
* `CoreLean.WilsonLoop.ArcSplitting.hol_rotate`: `U(γ) = U(J_0) U(I_1) U(J_1) ⋯ U(I_k) U(J_k)` for
  the path read from `start`.
* `CoreLean.WilsonLoop.Irrep.character_hol_rotate`: `χ(U(γ))` does not depend on the bond at which
  the reading of `γ` begins.

## Implementation notes

* The splitting is a structure of lists, not of positions: the pieces are the lists of their
  bonds and the only condition is the equation of the concatenation, which is what the products
  of the transports use.  The positions of the cuts are determined by the lengths of the pieces.
* The pieces may be empty: two intervals may be adjacent, and an interval of [WL], an arc of
  traversals, is nonempty, but nothing here needs that.
* The paths are any lists; for the loop `C` of an ensemble read on the lattice of the step, the
  path is `CoreLean.WilsonLoop.refinePath r C.bonds`, whose holonomy is `C.hol r`.  The arcs of
  [WL] consist of traversals, bonds of the scale of the step; here the cuts may be at any fine
  bond, which is more general.
* `start` is a natural number, read modulo the length of the path as in `List.rotate`; for
  `start = 0` the reading begins at the first bond of the path, which on a loop begins at its
  base point.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops` (traversals, arcs,
  (a) the intervals of a group, (c) the words) and `def:dressed-loop`; `eq:pre-grouping` (the
  cyclic order of each loop).
-/

namespace CoreLean.WilsonLoop

variable {β : Type*}

/-- **A splitting of a cyclic path at `k` intervals** ([WL] Section `sec:dressed-loops`): the
path `γ`, read from its bond number `start` (modulo its length), is the concatenation
`J_0 I_1 J_1 ⋯ I_k J_k` of the `k + 1` arcs `J_j = arc j` outside the intervals and the `k`
intervals `I_j = interval j`, in the order of the path.  On a loop the intervals are those of the
insertions of a family, and the word is formed with the transports along the arcs. -/
@[ext]
structure ArcSplitting (γ : List β) (k : ℕ) where
  /-- The number of the bond of the path at which the reading begins. -/
  start : ℕ
  /-- The arcs outside the intervals: `arc 0` from the bond `start` to the first interval,
  `arc j.succ` from the interval `j` to the next one, and `arc (Fin.last k)` from the last
  interval back to the bond `start`. -/
  arc : Fin (k + 1) → List β
  /-- The intervals, in the order of the path. -/
  interval : Fin k → List β
  /-- The path read from `start` is `J_0 I_1 J_1 ⋯ I_k J_k`. -/
  rotate_eq : γ.rotate start = arc 0 ++ (List.ofFn fun j ↦ interval j ++ arc j.succ).flatten

/-- **A loop read on a finer lattice does not repeat a bond**: for `r ≥ 1` the path
`refinePath r C.bonds` has no repeated bond, since it visits no site twice
(`CoreLean.WilsonLoop.Loop.nodup_refinePath`). -/
theorem Loop.nodup_refinePath_bonds {n r : ℕ} [NeZero n] (C : Loop n) (hr : 0 < r) :
    (refinePath r C.bonds).Nodup :=
  (C.nodup_refinePath hr).of_map _

namespace ArcSplitting

variable {γ : List β} {k : ℕ}

/-- The splitting without intervals, read from the first bond: the one arc is the whole path. -/
def whole (γ : List β) : ArcSplitting γ 0 where
  start := 0
  arc _ := γ
  interval := Fin.elim0
  rotate_eq := by simp

@[simp] theorem whole_start (γ : List β) : (whole γ).start = 0 := rfl

@[simp] theorem whole_arc (γ : List β) (j : Fin 1) : (whole γ).arc j = γ := rfl

/-- Without intervals, the one arc is the whole path read from `start`. -/
theorem arc_zero_eq_rotate (S : ArcSplitting γ 0) : S.arc 0 = γ.rotate S.start := by
  simp [S.rotate_eq]

/-- The lengths of the arcs and the intervals add up to the length of the path. -/
theorem length_add_sum (S : ArcSplitting γ k) :
    (S.arc 0).length + ∑ j, ((S.interval j).length + (S.arc j.succ).length) = γ.length := by
  rw [← List.length_rotate γ S.start, S.rotate_eq, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn]
  simp

/-- The piece `I_j J_{j+1}` is an arc of the path read from `start`. -/
theorem interval_append_arc_infix (S : ArcSplitting γ k) (j : Fin k) :
    S.interval j ++ S.arc j.succ <:+: γ.rotate S.start := by
  rw [S.rotate_eq]
  have hmem : S.interval j ++ S.arc j.succ ∈ List.ofFn fun j ↦ S.interval j ++ S.arc j.succ :=
    List.mem_ofFn.2 ⟨j, rfl⟩
  exact (List.infix_of_mem_flatten hmem).trans (List.suffix_append _ _).isInfix

/-- An interval is an arc, a list of consecutive bonds, of the path read from `start`. -/
theorem interval_infix (S : ArcSplitting γ k) (j : Fin k) :
    S.interval j <:+: γ.rotate S.start :=
  (List.prefix_append _ _).isInfix.trans (S.interval_append_arc_infix j)

/-- An arc outside the intervals is an arc of the path read from `start`. -/
theorem arc_infix (S : ArcSplitting γ k) (j : Fin (k + 1)) : S.arc j <:+: γ.rotate S.start := by
  cases j using Fin.cases with
  | zero => rw [S.rotate_eq]; exact (List.prefix_append _ _).isInfix
  | succ j => exact (List.suffix_append _ _).isInfix.trans (S.interval_append_arc_infix j)

/-- The pieces `J_0, I_1 J_1, …, I_k J_k` of the splitting, in the order of the path. -/
def pieces (S : ArcSplitting γ k) : List (List β) :=
  S.arc 0 :: List.ofFn fun j ↦ S.interval j ++ S.arc j.succ

/-- The concatenation of the pieces is the path read from `start`. -/
theorem flatten_pieces (S : ArcSplitting γ k) : S.pieces.flatten = γ.rotate S.start := by
  rw [pieces, List.flatten_cons, S.rotate_eq]

/-- On a path which does not repeat a bond, the concatenation of the pieces repeats no bond. -/
theorem nodup_flatten_pieces (S : ArcSplitting γ k) (h : γ.Nodup) : S.pieces.flatten.Nodup := by
  rw [S.flatten_pieces]
  exact List.nodup_rotate.2 h

/-- On a path which does not repeat a bond, no piece repeats a bond. -/
theorem nodup_of_mem_pieces (S : ArcSplitting γ k) (h : γ.Nodup) {l : List β}
    (hl : l ∈ S.pieces) : l.Nodup :=
  (List.nodup_flatten.1 (S.nodup_flatten_pieces h)).1 l hl

/-- **The pieces are pairwise disjoint** on a path which does not repeat a bond, such as a loop
([WL] Section `sec:dressed-loops`(a)). -/
theorem pairwise_disjoint_pieces (S : ArcSplitting γ k) (h : γ.Nodup) :
    S.pieces.Pairwise List.Disjoint :=
  (List.nodup_flatten.1 (S.nodup_flatten_pieces h)).2

section Disjoint

variable (S : ArcSplitting γ k) (h : γ.Nodup)
include h

/-- The first arc is disjoint from the later pieces. -/
theorem disjoint_arc_zero (j : Fin k) :
    (S.arc 0).Disjoint (S.interval j ++ S.arc j.succ) := by
  have := S.pairwise_disjoint_pieces h
  rw [pieces, List.pairwise_cons] at this
  exact this.1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)

/-- Two of the later pieces `I_i J_{i+1}`, `I_j J_{j+1}` are disjoint. -/
theorem disjoint_interval_append_arc {i j : Fin k} (hij : i ≠ j) :
    (S.interval i ++ S.arc i.succ).Disjoint (S.interval j ++ S.arc j.succ) := by
  have := S.pairwise_disjoint_pieces h
  rw [pieces, List.pairwise_cons, List.pairwise_ofFn] at this
  rcases hij.lt_or_gt with hlt | hlt
  · exact this.2 hlt
  · exact (this.2 hlt).symm

/-- An interval is disjoint from the arc which follows it. -/
theorem disjoint_interval_arc_succ (j : Fin k) : (S.interval j).Disjoint (S.arc j.succ) :=
  (S.nodup_of_mem_pieces h (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩))).disjoint

/-- **The intervals are pairwise disjoint** on a path which does not repeat a bond, such as a
loop ([WL] Section `sec:dressed-loops`(a)). -/
theorem disjoint_interval {i j : Fin k} (hij : i ≠ j) :
    (S.interval i).Disjoint (S.interval j) :=
  fun _ hi hj ↦ S.disjoint_interval_append_arc h hij (List.mem_append_left _ hi)
    (List.mem_append_left _ hj)

/-- An arc outside the intervals is disjoint from every interval. -/
theorem disjoint_arc_interval (i : Fin (k + 1)) (j : Fin k) :
    (S.arc i).Disjoint (S.interval j) := by
  cases i using Fin.cases with
  | zero => exact fun _ hi hj ↦ S.disjoint_arc_zero h j hi (List.mem_append_left _ hj)
  | succ i =>
    rcases eq_or_ne i j with rfl | hij
    · exact (S.disjoint_interval_arc_succ h i).symm
    · exact fun _ hi hj ↦ S.disjoint_interval_append_arc h hij (List.mem_append_right _ hi)
        (List.mem_append_left _ hj)

/-- The arcs outside the intervals are pairwise disjoint. -/
theorem disjoint_arc {i j : Fin (k + 1)} (hij : i ≠ j) : (S.arc i).Disjoint (S.arc j) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact fun _ hi hj ↦ S.disjoint_arc_zero h j hi (List.mem_append_right _ hj)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun _ hi hj ↦ S.disjoint_arc_zero h i hj (List.mem_append_right _ hi)
    | succ j =>
      exact fun _ hi hj ↦ S.disjoint_interval_append_arc h (fun e ↦ hij (congrArg _ e))
        (List.mem_append_right _ hi) (List.mem_append_right _ hj)

end Disjoint

section Refine

variable {n r : ℕ} [NeZero n] {C : Loop n}

/-- **The intervals of a splitting of a loop are pairwise disjoint** ([WL] Section
`sec:dressed-loops`(a)): for a loop read on a lattice with `r ≥ 1` times as many sites per
side. -/
theorem disjoint_interval_refinePath (S : ArcSplitting (refinePath r C.bonds) k) (hr : 0 < r)
    {i j : Fin k} (hij : i ≠ j) : (S.interval i).Disjoint (S.interval j) :=
  S.disjoint_interval (C.nodup_refinePath_bonds hr) hij

end Refine

end ArcSplitting

/-! ### The transports along the pieces -/

section GField

variable {N m : ℕ} {G : GaugeGroup N}

/-- The parallel transport along a concatenation of paths is the ordered product of the
transports along the paths ([WL], the transport `U(γ) = U(b₁) ⋯ U(b_k)` before
`eq:lattice-measure`). -/
theorem GField.hol_flatten (V : GField G m) (L : List (List (Bond m))) :
    V.hol L.flatten = (L.map V.hol).prod := by
  induction L with
  | nil => rfl
  | cons γ L ih => rw [List.flatten_cons, GField.hol_append, ih, List.map_cons, List.prod_cons]

/-- **The transport along a loop is the ordered product of the transports along its pieces**:
for the path read from `start`, `U(γ) = U(J_0) U(I_1) U(J_1) ⋯ U(I_k) U(J_k)` ([WL] Section
`sec:dressed-loops`(c), the ordered product along the loop). -/
theorem ArcSplitting.hol_rotate {γ : List (Bond m)} {k : ℕ} (S : ArcSplitting γ k)
    (V : GField G m) :
    V.hol (γ.rotate S.start) =
      V.hol (S.arc 0) * (List.ofFn fun j ↦ V.hol (S.interval j) * V.hol (S.arc j.succ)).prod := by
  rw [S.rotate_eq, GField.hol_append, GField.hol_flatten, List.map_ofFn]
  simp only [Function.comp_def, GField.hol_append]

/-- **The character of the transport along a cyclic path does not depend on the bond at which the
reading begins**: `χ(U(γ))` is unchanged when `γ` is rotated ([WL] Section `sec:dressed-loops`(c)
and `eq:pre-grouping`: the words are formed in the cyclic order of each loop). -/
theorem Irrep.character_hol_rotate (π : Irrep G) (V : GField G m) (γ : List (Bond m)) (s : ℕ) :
    π.character (V.hol (γ.rotate s)) = π.character (V.hol γ) := by
  rw [List.rotate_eq_drop_append_take_mod, GField.hol_append, π.character_mul_comm,
    ← GField.hol_append, List.take_append_drop]

end GField

end CoreLean.WilsonLoop
