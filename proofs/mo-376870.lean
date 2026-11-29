import OMAStatements.S_mo_376870

/-!
Answer to MathOverflow 376870: a `43 × 61` rectangle cut into ten pairwise non-congruent tiles, all with
half-perimeter `38`: `8 × 30, 16 × 22, 11 × 27, 35 × 3, 1 × 37, 23 × 15, 26 × 12, 17 × 21, 19 × 19, 7 × 31`
(found by a computer search; every unit cell is checked by `decide`).
-/

namespace OMA.P376870

open OMA.S_mo_376870

def tiles : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 8, 30), (26, 18, 16, 22), (8, 3, 11, 27), (8, 0, 35, 3), (42, 3, 1, 37),
   (19, 3, 23, 15), (0, 49, 26, 12), (26, 40, 17, 21), (0, 30, 19, 19), (19, 18, 7, 31)]

set_option maxHeartbeats 0 in
theorem dissection : IsDissection 43 61 tiles := by
  unfold IsDissection Covers
  decide +kernel

theorem noncongruent : tiles.Pairwise (fun t u => ¬ TileCongruent t u) := by
  unfold TileCongruent
  decide +kernel

theorem isoperimetric : ∀ t ∈ tiles, ∀ u ∈ tiles, t.2.2.1 + t.2.2.2 = u.2.2.1 + u.2.2.2 := by
  decide +kernel

end OMA.P376870

theorem OMA.solution : type_of% @OMA.S_mo_376870.main :=
  ⟨43, 61, OMA.P376870.tiles, OMA.P376870.dissection, OMA.P376870.noncongruent,
    OMA.P376870.isoperimetric, by decide, Or.inr (by decide)⟩
