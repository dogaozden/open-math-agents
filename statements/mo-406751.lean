import Mathlib

/-!
# Finding minimal common subdistributions

Source: https://mathoverflow.net/questions/406751

The multiplicities of symbols in each part of each word are the input data.
Choose word zero as the reference. Subtract its part multiplicities from each
other word's part multiplicities. A nontrivial subdistribution is exactly a
nonempty proper choice of parts whose difference vector sums to zero. The
algorithm enumerates all such choices, retaining the inclusion-minimal ones.
-/
namespace OMA.S_mo_406751

abbrev Counts (w p a : ℕ) := Fin (w+1) → Fin p → Fin a → ℕ

def Common {w p a : ℕ} (c : Counts w p a) (S : Finset (Fin p)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ i j, ∑ b ∈ S, c i b j = ∑ b ∈ S, c 0 b j

def candidates {w p a : ℕ} (c : Counts w p a) : Finset (Finset (Fin p)) :=
  Finset.univ.powerset.filter fun S =>
    S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ i j, (∑ b ∈ S, ((c i b j : ℤ) - c 0 b j)) = 0

def minimal {w p a : ℕ} (c : Counts w p a) : Finset (Finset (Fin p)) :=
  (candidates c).filter fun S =>
    ∀ T ∈ candidates c, ¬ T ⊂ S

theorem main : ∀ (w p a : ℕ) (c : Counts w p a) (S : Finset (Fin p)),
  (S ∈ candidates c ↔ Common c S) ∧
  (S ∈ minimal c ↔ Common c S ∧ ∀ T, Common c T → ¬ T ⊂ S) := by
  sorry

end OMA.S_mo_406751
