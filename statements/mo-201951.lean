import Mathlib

/-!
# No angular improvement on the universal bound for the two line fits

Source: https://mathoverflow.net/questions/201951.
Even after choosing the signs of the unit directions to minimize their distance,
the worst-case discrepancy is √2: the two fitting lines can be uniquely determined
and perpendicular. `sq` is the squared perpendicular distance formula in the post.
-/
namespace OMA.S_mo_201951

abbrev Plane := ℝ × ℝ

def dot (x y : Plane) : ℝ := x.1*y.1 + x.2*y.2

def unit (x : Plane) : Prop := dot x x = 1

def sq (p v : Plane) : ℝ := dot p p - (dot p v)^2

noncomputable def cost (P : Finset Plane) (v : Plane) : ℝ := ∑ p ∈ P, Real.sqrt (sq p v)

noncomputable def costSq (P : Finset Plane) (v : Plane) : ℝ := ∑ p ∈ P, sq p v

noncomputable def lineDist (u v : Plane) : ℝ := Real.sqrt (2 - 2 * |dot u v|)

theorem main :
    (∀ {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
      ‖u‖ = 1 → ‖v‖ = 1 → min ‖u - v‖ ‖u + v‖ ≤ Real.sqrt 2) ∧
    ∃ P : Finset Plane, ∃ u v : Plane, unit u ∧ unit v ∧ lineDist u v = Real.sqrt 2 ∧
      (∀ w, unit w → costSq P u ≤ costSq P w ∧
        (costSq P w = costSq P u ↔ w = u ∨ w = -u)) ∧
      (∀ w, unit w → cost P v ≤ cost P w ∧
        (cost P w = cost P v ↔ w = v ∨ w = -v)) := by
  sorry

end OMA.S_mo_201951
