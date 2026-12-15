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

Check with: `lake env lean PerfectMondrian24.lean` inside any project depending on Mathlib.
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

#print axioms PMP.Certificate.perfect_24
