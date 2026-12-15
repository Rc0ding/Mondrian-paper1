import Mathlib

/-!
# A perfect Mondrian partition of an integer square into 24 rooms (standalone check)

Only Mathlib is imported. The model below (`Room`, `PMP`, `PMP.NonCongruent`) is small:
a room is the set of unit cells `[x, x+w) × [y, y+h)`, and a `PMP`
is a family of `k ≥ 2` rooms that are pairwise disjoint, cover the `W × H` grid, have a common
area `A` and pairwise different dimensions `(w, h)`. `PMP.NonCongruent` additionally forbids a
room from being the rotation of another one. Together they say that the rooms are pairwise
noncongruent.

The kernel checks the 24 rows of `rooms` by `decide +kernel`. Coverage follows from
disjointness and a cardinality count, so no enumeration of the cells is needed.

The second part of this file (`PMP.theorem_one`) states the same theorem for the closed rectangles
of the Euclidean plane `ℂ`: they cover exactly the square, their interiors are pairwise disjoint,
no isometry of the plane maps one onto another, and the `48` widths and heights are distinct.

Check with: `lake env lean PerfectMondrian24Geom.lean` inside any project depending on Mathlib.
-/

open Finset

/-- The integer rectangle `[x, x+w) × [y, y+h)`. -/
structure Room where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

namespace Room

/-- The unit cells of a room. -/
def cells (r : Room) : Finset (ℕ × ℕ) := Ico r.x (r.x + r.w) ×ˢ Ico r.y (r.y + r.h)

lemma card_cells (r : Room) : r.cells.card = r.w * r.h := by
  simp [cells, card_product]

lemma mem_cells_iff (r : Room) (a b : ℕ) :
    (a, b) ∈ r.cells ↔ (r.x ≤ a ∧ a < r.x + r.w) ∧ (r.y ≤ b ∧ b < r.y + r.h) := by
  simp only [cells, mem_product, mem_Ico]

end Room

/-- A partition of the `W × H` grid into `k ≥ 2` rooms of common area `A`, no two of which have
the same dimensions `(w, h)`. -/
structure PMP (W H k : ℕ) where
  room : Fin k → Room
  wpos : ∀ i, 0 < (room i).w
  hpos : ∀ i, 0 < (room i).h
  disj : ∀ i j, i ≠ j → Disjoint (room i).cells (room j).cells
  cover : univ.biUnion (fun i => (room i).cells) = range W ×ˢ range H
  A : ℕ
  area : ∀ i, (room i).w * (room i).h = A
  inj : ∀ i j, (room i).w = (room j).w → (room i).h = (room j).h → i = j
  two : 2 ≤ k

/-- No room is a rotation of another (with `PMP.inj`: the rooms are pairwise noncongruent). -/
def PMP.NonCongruent {W H k : ℕ} (P : PMP W H k) : Prop :=
  ∀ i j, (P.room i).w = (P.room j).h → (P.room i).h = (P.room j).w → i = j

namespace PMP.Certificate

private abbrev fits (n a : ℕ) (r : Room) : Prop :=
  0 < r.w ∧ 0 < r.h ∧ r.x + r.w ≤ n ∧ r.y + r.h ≤ n ∧ r.w * r.h = a

private abbrev apart (r s : Room) : Prop :=
  (r.x + r.w ≤ s.x ∨ s.x + s.w ≤ r.x ∨ r.y + r.h ≤ s.y ∨ s.y + s.h ≤ r.y) ∧
    r.w ≠ s.w ∧ r.w ≠ s.h ∧ r.h ≠ s.w

private theorem sound {n a : ℕ} (rs : List Room)
    (htwo : 2 ≤ rs.length) (harea : rs.length * a = n * n)
    (hf : ∀ r ∈ rs, fits n a r) (hp : rs.Pairwise apart) :
    ∃ P : PMP n n rs.length, P.NonCongruent ∧ P.A = a := by
  have good (i : Fin rs.length) := hf (rs.get i) (rs.get_mem i)
  have sep (i j : Fin rs.length) (hne : i ≠ j) : apart (rs.get i) (rs.get j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hp.rel_get_of_lt h
    · obtain ⟨hd, hw, hwh, hhw⟩ := hp.rel_get_of_lt h
      exact ⟨by omega, Ne.symm hw, Ne.symm hhw, Ne.symm hwh⟩
  have disj (i j : Fin rs.length) (hne : i ≠ j) :
      Disjoint (rs.get i).cells (rs.get j).cells := by
    refine disjoint_left.mpr ?_
    rintro ⟨x, y⟩ hi hj
    rw [Room.mem_cells_iff] at hi hj
    have := (sep i j hne).1
    omega
  have cover : univ.biUnion (fun i => (rs.get i).cells) = range n ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · rintro ⟨x, y⟩ h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      rw [Room.mem_cells_iff] at hi
      obtain ⟨_, _, hx, hy, _⟩ := good i
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    · rw [card_product, card_range, card_biUnion (by
        intro i _ j _ h
        exact disj i j h)]
      have ha (i : Fin rs.length) : (rs.get i).cells.card = a :=
        (rs.get i).card_cells.trans (good i).2.2.2.2
      simp only [ha, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, harea, le_refl]
  let P : PMP n n rs.length :=
    { room := rs.get
      wpos := fun i => (good i).1
      hpos := fun i => (good i).2.1
      disj := disj
      cover := cover
      A := a
      area := fun i => (good i).2.2.2.2
      inj := fun i j hw _ => by
        by_contra h
        exact (sep i j h).2.1 hw
      two := htwo }
  refine ⟨P, ?_, rfl⟩
  intro i j h _
  by_contra hne
  exact (sep i j hne).2.2.1 h

private def rooms : List Room :=
  [⟨1848000, 2328480, 1848000, 443520⟩,
   ⟨1848000, 2772000, 616000, 1330560⟩,
   ⟨1386000, 2328480, 462000, 1774080⟩,
   ⟨0, 3511200, 1386000, 591360⟩,
   ⟨1386000, 1618848, 1155000, 709632⟩,
   ⟨0, 4102560, 2464000, 332640⟩,
   ⟨952875, 1618848, 433125, 1892352⟩,
   ⟨952875, 1102752, 1588125, 516096⟩,
   ⟨0, 2651040, 952875, 860160⟩,
   ⟨423500, 1102752, 529375, 1548288⟩,
   ⟨423500, 715680, 2117500, 387072⟩,
   ⟨0, 715680, 423500, 1935360⟩,
   ⟨2541000, 715680, 508200, 1612800⟩,
   ⟨0, 446880, 3049200, 268800⟩,
   ⟨3049200, 446880, 435600, 1881600⟩,
   ⟨0, 211680, 3484800, 235200⟩,
   ⟨3484800, 211680, 387200, 2116800⟩,
   ⟨0, 0, 3872000, 211680⟩,
   ⟨3872000, 0, 352000, 2328480⟩,
   ⟨2464000, 2772000, 492800, 1663200⟩,
   ⟨2956800, 2772000, 739200, 1108800⟩,
   ⟨3696000, 2328480, 528000, 1552320⟩,
   ⟨4224000, 0, 211200, 3880800⟩,
   ⟨2956800, 3880800, 1478400, 554400⟩]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- All the rooms have integer sides, the same area, and distinct shapes up to rotation. -/
theorem perfect_24 :
    ∃ P : PMP 4435200 4435200 24,
      P.NonCongruent ∧ P.A = 819624960000 := by
  exact sound (n := 4435200) (a := 819624960000) rooms
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end PMP.Certificate

/-! ## The geometric statement: real rectangles in the Euclidean plane `ℂ` -/

/-- The closed rectangle `[x, x+w] × [y, y+h]` in the plane. -/
def Room.box (r : Room) : Set ℂ :=
  {z | (r.x : ℝ) ≤ z.re ∧ z.re ≤ r.x + r.w ∧ (r.y : ℝ) ≤ z.im ∧ z.im ≤ r.y + r.h}

lemma Room.interior_box (r : Room) :
    interior r.box =
      {z : ℂ | (r.x : ℝ) < z.re ∧ z.re < r.x + r.w ∧ (r.y : ℝ) < z.im ∧ z.im < r.y + r.h} := by
  have : r.box = {z : ℂ | (r.x : ℝ) ≤ z.re} ∩ ({z : ℂ | z.re ≤ r.x + r.w} ∩
      ({z : ℂ | (r.y : ℝ) ≤ z.im} ∩ {z : ℂ | z.im ≤ r.y + r.h})) := by
    ext z; simp [Room.box]
  rw [this, interior_inter, interior_inter, interior_inter, Complex.interior_setOfPred_le_re,
    Complex.interior_setOfPred_re_le, Complex.interior_setOfPred_le_im, Complex.interior_setOfPred_im_le]
  ext z; simp

lemma exists_cell {n : ℕ} (hn : 0 < n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ n) :
    ∃ a : ℕ, a < n ∧ (a : ℝ) ≤ t ∧ t ≤ a + 1 := by
  rcases lt_or_eq_of_le h1 with h | h
  · exact ⟨⌊t⌋₊, (Nat.floor_lt h0).mpr h, Nat.floor_le h0, (Nat.lt_floor_add_one t).le⟩
  · have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    exact ⟨n - 1, by omega, by linarith, by linarith⟩

namespace PMP

variable {W H k : ℕ}

/-- The closed rectangles cover exactly the closed `W × H` rectangle. -/
theorem iUnion_box (P : PMP W H k) :
    (⋃ i, (P.room i).box) = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ W ∧ 0 ≤ z.im ∧ z.im ≤ H} := by
  have sub (i : Fin k) :
      (P.room i).x + (P.room i).w ≤ W ∧ (P.room i).y + (P.room i).h ≤ H := by
    have hw := P.wpos i
    have hh := P.hpos i
    have hmem : ((P.room i).x + (P.room i).w - 1, (P.room i).y + (P.room i).h - 1) ∈
        range W ×ˢ range H := by
      rw [← P.cover]
      exact mem_biUnion.mpr ⟨i, mem_univ i, by rw [Room.mem_cells_iff]; omega⟩
    simp only [mem_product, mem_range] at hmem
    omega
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Room.box]
  constructor
  · rintro ⟨i, h1, h2, h3, h4⟩
    have hx : ((P.room i).x : ℝ) + (P.room i).w ≤ W := by exact_mod_cast (sub i).1
    have hy : ((P.room i).y : ℝ) + (P.room i).h ≤ H := by exact_mod_cast (sub i).2
    exact ⟨(Nat.cast_nonneg _).trans h1, h2.trans hx, (Nat.cast_nonneg _).trans h3, h4.trans hy⟩
  · rintro ⟨h1, h2, h3, h4⟩
    let i0 : Fin k := ⟨0, by have := P.two; omega⟩
    have hW : 0 < W := by have := (sub i0).1; have := P.wpos i0; omega
    have hH : 0 < H := by have := (sub i0).2; have := P.hpos i0; omega
    obtain ⟨a, ha, ha1, ha2⟩ := exists_cell hW h1 h2
    obtain ⟨b, hb, hb1, hb2⟩ := exists_cell hH h3 h4
    have hab : (a, b) ∈ univ.biUnion (fun i => (P.room i).cells) := by
      rw [P.cover]; exact mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hab
    rw [Room.mem_cells_iff] at hi
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hi
    have d1 : ((P.room i).x : ℝ) ≤ a := by exact_mod_cast c1
    have d2 : (a : ℝ) + 1 ≤ (P.room i).x + (P.room i).w := by exact_mod_cast c2
    have d3 : ((P.room i).y : ℝ) ≤ b := by exact_mod_cast c3
    have d4 : (b : ℝ) + 1 ≤ (P.room i).y + (P.room i).h := by exact_mod_cast c4
    exact ⟨i, by linarith, by linarith, by linarith, by linarith⟩

/-- Two different rectangles have disjoint interiors. -/
theorem disjoint_interior (P : PMP W H k) {i j : Fin k} (hne : i ≠ j) :
    Disjoint (interior (P.room i).box) (interior (P.room j).box) := by
  rw [Set.disjoint_left]
  intro z hi hj
  rw [Room.interior_box] at hi hj
  obtain ⟨a1, a2, a3, a4⟩ := hi
  obtain ⟨b1, b2, b3, b4⟩ := hj
  have hre : 0 ≤ z.re := (Nat.cast_nonneg _).trans a1.le
  have him : 0 ≤ z.im := (Nat.cast_nonneg _).trans a3.le
  have key (r : Room) (c1 : (r.x : ℝ) < z.re) (c2 : z.re < r.x + r.w)
      (c3 : (r.y : ℝ) < z.im) (c4 : z.im < r.y + r.h) : (⌊z.re⌋₊, ⌊z.im⌋₊) ∈ r.cells := by
    rw [Room.mem_cells_iff]
    exact ⟨⟨Nat.le_floor c1.le, (Nat.floor_lt hre).mpr (by push_cast; exact c2)⟩,
      ⟨Nat.le_floor c3.le, (Nat.floor_lt him).mpr (by push_cast; exact c4)⟩⟩
  exact Finset.disjoint_left.mp (P.disj i j hne) (key _ a1 a2 a3 a4) (key _ b1 b2 b3 b4)

end PMP

lemma Room.diam_box (r : Room) :
    Metric.diam r.box = √((r.w : ℝ) ^ 2 + (r.h : ℝ) ^ 2) := by
  have bound : ∀ z ∈ r.box, ∀ z' ∈ r.box, dist z z' ≤ √((r.w : ℝ) ^ 2 + (r.h : ℝ) ^ 2) := by
    rintro z ⟨h1, h2, h3, h4⟩ z' ⟨k1, k2, k3, k4⟩
    rw [Complex.dist_eq_re_im]
    apply Real.sqrt_le_sqrt
    have f1 : (z.re - z'.re) ^ 2 ≤ (r.w : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have f2 : (z.im - z'.im) ^ 2 ≤ (r.h : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) bound
  · have b : Bornology.IsBounded r.box :=
      Metric.isBounded_iff.mpr ⟨_, fun z hz z' hz' => bound z hz z' hz'⟩
    have p : (⟨r.x, r.y⟩ : ℂ) ∈ r.box := by simp [Room.box]
    have q : (⟨r.x + r.w, r.y + r.h⟩ : ℂ) ∈ r.box := by simp [Room.box]
    have := Metric.dist_le_diam_of_mem b p q
    rw [Complex.dist_eq_re_im] at this
    simpa using this

namespace PMP

variable {W H k : ℕ}

/-- No isometry of the plane maps one rectangle onto another one. -/
theorem not_congruent (P : PMP W H k) (hP : P.NonCongruent) {i j : Fin k} (hne : i ≠ j)
    (e : ℂ ≃ᵢ ℂ) : e '' (P.room i).box ≠ (P.room j).box := by
  intro h
  have hd : Metric.diam (P.room i).box = Metric.diam (P.room j).box := by
    rw [← h, IsometryEquiv.diam_image]
  rw [Room.diam_box, Room.diam_box, Real.sqrt_inj (by positivity) (by positivity)] at hd
  have a : ((P.room i).w : ℤ) ^ 2 + ((P.room i).h : ℤ) ^ 2 =
      ((P.room j).w : ℤ) ^ 2 + ((P.room j).h : ℤ) ^ 2 := by exact_mod_cast hd
  have hA : (P.room i).w * (P.room i).h = (P.room j).w * (P.room j).h :=
    (P.area i).trans (P.area j).symm
  have b : ((P.room i).w : ℤ) * (P.room i).h = (P.room j).w * (P.room j).h := by
    exact_mod_cast hA
  have hprod : (((P.room i).w : ℤ) ^ 2 - ((P.room j).w : ℤ) ^ 2) *
      (((P.room i).w : ℤ) ^ 2 - ((P.room j).h : ℤ) ^ 2) = 0 := by
    linear_combination ((P.room i).w : ℤ) ^ 2 * a -
      (((P.room i).w : ℤ) * (P.room i).h + (P.room j).w * (P.room j).h) * b
  rcases mul_eq_zero.mp hprod with h1 | h1
  · have e1 : ((P.room i).w : ℤ) = (P.room j).w :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    have hw : (P.room i).w = (P.room j).w := by exact_mod_cast e1
    have hh : (P.room i).h = (P.room j).h :=
      Nat.eq_of_mul_eq_mul_left (P.wpos i) (by rw [hA, hw])
    exact hne (P.inj i j hw hh)
  · have e1 : ((P.room i).w : ℤ) = (P.room j).h :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
    have hw : (P.room i).w = (P.room j).h := by exact_mod_cast e1
    have hh : (P.room i).h = (P.room j).w :=
      Nat.eq_of_mul_eq_mul_left (P.wpos i) (by rw [hA, hw, mul_comm])
    exact hne (hP i j hw hh)

/-- If the common area is not a square, the `2k` widths and heights are pairwise distinct. -/
theorem sides_injective (P : PMP W H k) (hP : P.NonCongruent) (hA : ¬ IsSquare P.A) :
    Function.Injective
      (Sum.elim (fun i => (P.room i).w) (fun i => (P.room i).h) : Fin k ⊕ Fin k → ℕ) := by
  have ar (i j : Fin k) : (P.room i).w * (P.room i).h = (P.room j).w * (P.room j).h :=
    (P.area i).trans (P.area j).symm
  have eqw (i j : Fin k) (h : (P.room i).w = (P.room j).w) : i = j :=
    P.inj i j h (Nat.eq_of_mul_eq_mul_left (P.wpos i) (by rw [ar i j, h]))
  have eqh (i j : Fin k) (h : (P.room i).h = (P.room j).h) : i = j :=
    P.inj i j (Nat.eq_of_mul_eq_mul_right (P.hpos i) (by rw [ar i j, h])) h
  have ne (i j : Fin k) : (P.room i).w ≠ (P.room j).h := by
    intro h
    have h' : (P.room i).h = (P.room j).w :=
      Nat.eq_of_mul_eq_mul_left (P.wpos i) (by rw [ar i j, h, mul_comm])
    obtain rfl := hP i j h h'
    exact hA ⟨(P.room i).w, by rw [← P.area i, ← h]⟩
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (eqw i j h)
  · exact (ne i j h).elim
  · exact (ne j i h.symm).elim
  · exact congrArg Sum.inr (eqh i j h)

/-- Theorem 1 of the article, stated for closed rectangles of the Euclidean plane. -/
theorem theorem_one :
    ∃ r : Fin 24 → Room,
      (∀ i, 0 < (r i).w ∧ 0 < (r i).h ∧ (r i).w * (r i).h = 819624960000) ∧
      24 * 819624960000 = 4435200 ^ 2 ∧
      (⋃ i, (r i).box) = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 4435200 ∧ 0 ≤ z.im ∧ z.im ≤ 4435200} ∧
      (∀ i j, i ≠ j → Disjoint (interior (r i).box) (interior (r j).box)) ∧
      (∀ i j, i ≠ j → ∀ e : ℂ ≃ᵢ ℂ, e '' (r i).box ≠ (r j).box) ∧
      Function.Injective
        (Sum.elim (fun i => (r i).w) (fun i => (r i).h) : Fin 24 ⊕ Fin 24 → ℕ) := by
  obtain ⟨P, hP, hA⟩ := PMP.Certificate.perfect_24
  refine ⟨P.room, fun i => ⟨P.wpos i, P.hpos i, (P.area i).trans hA⟩, by norm_num, ?_,
    fun i j h => P.disjoint_interior h, fun i j h e => P.not_congruent hP h e,
    P.sides_injective hP ?_⟩
  · have := P.iUnion_box
    push_cast at this
    exact this
  · rw [hA]
    rintro ⟨m, hm⟩
    rcases Nat.lt_or_ge m 905332 with h | h
    · have : m ≤ 905331 := by omega
      nlinarith
    · nlinarith

end PMP

#print axioms PMP.Certificate.perfect_24
#print axioms PMP.theorem_one
