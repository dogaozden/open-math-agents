import OMAStatements.S_mo_332441

/-!
Answer to MathOverflow 332441: for `n = d = 3` and `k = 1` the groups `G_3(3, 1)` and `G_3(3, 2)`
coincide (both are the alternating group on the 27 unit cubes, found with GAP).

* `G_3(3, 2) ≤ G_3(3, 1)`: a 2-shift (a planar layer moved in direction `i`) is the product of the three
  1-shifts moving the three lines of that layer in direction `i`.
* `G_3(3, 1) ≤ G_3(3, 2)`: every one of the 27 line shifts is an explicit word (length ≤ 39) in the 18
  plane shifts. The words were found with GAP and are checked here by `decide` on all 27 points.
-/

namespace OMA.P332441

open OMA.S_mo_332441

/-- The 18 plane shifts (2-shifts) of `(ZMod 3)^3`: layer sets, directions and layer values. -/
def gS : List (Finset (Fin 3)) := [{0, 1}, {0, 1}, {0, 1}, {0, 1}, {0, 1}, {0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}, {1, 2}]

def gi : List (Fin 3) := [0, 0, 0, 1, 1, 1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2]

def gy : List (Fin 3 → ZMod 3) := [![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 0, 0], ![0, 1, 0], ![0, 2, 0], ![0, 0, 0], ![0, 1, 0], ![0, 2, 0], ![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![0, 0, 0], ![1, 0, 0], ![2, 0, 0]]

def gen (k : Fin 18) : Equiv.Perm (Fin 3 → ZMod 3) :=
  shift (gS.getD k.val ∅) (gi.getD k.val 0) (gy.getD k.val 0)

theorem gen_valid : ∀ k : Fin 18, (gS.getD k.val ∅).card = 2 ∧ gi.getD k.val 0 ∈ gS.getD k.val ∅ := by
  decide +kernel

/-- Words in the plane shifts for the 27 line shifts, indexed by direction and the two fixed
coordinates. -/
def table : List (List (Fin 18)) :=
  [[6, 1, 1, 9, 1, 9, 9, 0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [9, 1, 1, 9, 9, 1, 0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [3, 7, 7, 3, 3, 7, 6, 6, 12, 12, 0, 12, 6, 14, 14, 0, 14, 6, 6, 3, 6, 12, 12, 0, 12, 6, 12, 12, 0, 12, 6, 6],
    [4, 6, 4, 4, 6, 6, 9, 1, 1, 9, 9, 1, 0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [7, 4, 6, 6, 4, 4, 3, 6, 6, 3, 3, 6, 0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [6, 6, 12, 12, 0, 12, 6, 14, 14, 0, 14, 6, 6, 3, 6, 12, 12, 0, 12, 6, 12, 12, 0, 12, 6, 6],
    [1, 10, 0, 0, 10, 10, 9, 0, 0, 9, 9, 0, 6, 6, 12, 12, 0, 12, 6, 14, 14, 0, 14, 6, 6, 3, 6, 12, 12, 0, 12, 6, 12, 12, 0, 12, 6, 6],
    [2, 7, 7, 4, 6, 4, 4, 3, 6, 3, 3, 6, 6, 0, 0, 15, 15, 6, 15, 0, 17, 17, 6, 17, 0, 0, 9, 0, 15, 15, 6, 15, 0, 15, 15, 6, 15, 0, 0],
    [12, 4, 4, 15, 4, 15, 15, 3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [15, 4, 4, 15, 15, 4, 3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [0, 13, 13, 0, 0, 13, 12, 12, 6, 6, 3, 6, 12, 8, 8, 3, 8, 12, 12, 0, 12, 6, 6, 3, 6, 12, 6, 6, 3, 6, 12, 12],
    [1, 12, 1, 1, 12, 12, 15, 4, 4, 15, 15, 4, 3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [13, 1, 12, 12, 1, 1, 0, 12, 12, 0, 0, 12, 3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [12, 12, 6, 6, 3, 6, 12, 8, 8, 3, 8, 12, 12, 0, 12, 6, 6, 3, 6, 12, 6, 6, 3, 6, 12, 12],
    [4, 16, 3, 3, 16, 16, 15, 3, 3, 15, 15, 3, 12, 12, 6, 6, 3, 6, 12, 8, 8, 3, 8, 12, 12, 0, 12, 6, 6, 3, 6, 12, 6, 6, 3, 6, 12, 12],
    [5, 13, 13, 1, 12, 1, 1, 0, 12, 0, 0, 12, 12, 3, 3, 9, 9, 12, 9, 3, 11, 11, 12, 11, 3, 3, 15, 3, 9, 9, 12, 9, 3, 9, 9, 12, 9, 3, 3],
    [15, 10, 10, 12, 10, 12, 12, 9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9],
    [12, 10, 10, 12, 12, 10, 9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9],
    [9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9],
    [6, 16, 16, 6, 6, 16, 15, 15, 0, 0, 9, 0, 15, 2, 2, 9, 2, 15, 15, 6, 15, 0, 0, 9, 0, 15, 0, 0, 9, 0, 15, 15],
    [7, 15, 7, 7, 15, 15, 12, 10, 10, 12, 12, 10, 9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9],
    [16, 7, 15, 15, 7, 7, 6, 15, 15, 6, 6, 15, 9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9],
    [15, 15, 0, 0, 9, 0, 15, 2, 2, 9, 2, 15, 15, 6, 15, 0, 0, 9, 0, 15, 0, 0, 9, 0, 15, 15],
    [10, 13, 9, 9, 13, 13, 12, 9, 9, 12, 12, 9, 15, 15, 0, 0, 9, 0, 15, 2, 2, 9, 2, 15, 15, 6, 15, 0, 0, 9, 0, 15, 0, 0, 9, 0, 15, 15],
    [11, 16, 16, 7, 15, 7, 7, 6, 15, 6, 6, 15, 15, 9, 9, 3, 3, 15, 3, 9, 5, 5, 15, 5, 9, 9, 12, 9, 3, 3, 15, 3, 9, 3, 3, 15, 3, 9, 9]]

/-- The other two coordinates of direction `i`, in increasing order. -/
def oth1 (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

def oth2 (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

def W (i : Fin 3) (y : Fin 3 → ZMod 3) : List (Fin 18) :=
  table.getD (i.val * 9 + (y (oth1 i)).val * 3 + (y (oth2 i)).val) []

set_option maxHeartbeats 0 in
theorem key1 : ∀ i : Fin 3, ∀ y : Fin 3 → ZMod 3, shift {i} i y = ((W i y).map gen).prod := by
  decide +kernel

/-- The other element of a two-element layer set `S` containing `i`. -/
def oth (S : Finset (Fin 3)) (i : Fin 3) : Fin 3 :=
  if (0 : Fin 3) ∈ S ∧ (0 : Fin 3) ≠ i then 0 else if (1 : Fin 3) ∈ S ∧ (1 : Fin 3) ≠ i then 1 else 2

set_option maxHeartbeats 0 in
theorem key2 : ∀ S : Finset (Fin 3), S.card = 2 → ∀ i ∈ S, ∀ y : Fin 3 → ZMod 3,
    shift S i y = ((List.finRange 3).map fun c => shift {i} i (Function.update y (oth S i) c)).prod := by
  decide +kernel

theorem le12 : G 3 3 1 ≤ G 3 3 2 := by
  refine (Subgroup.closure_le _).2 ?_
  rintro σ ⟨S, i, hi, y, hS, rfl⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
  obtain rfl := Finset.mem_singleton.1 hi
  rw [key1]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨_, _, (gen_valid k).2, _, (gen_valid k).1, rfl⟩

theorem le21 : G 3 3 2 ≤ G 3 3 1 := by
  refine (Subgroup.closure_le _).2 ?_
  rintro σ ⟨S, i, hi, y, hS, rfl⟩
  rw [key2 S hS i hi y]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨{i}, i, Finset.mem_singleton_self i, _, Finset.card_singleton i, rfl⟩

end OMA.P332441

theorem OMA.solution : type_of% @OMA.S_mo_332441.main :=
  ⟨3, 3, 1, by norm_num, le_refl 1, by norm_num, le_antisymm OMA.P332441.le12 OMA.P332441.le21⟩
