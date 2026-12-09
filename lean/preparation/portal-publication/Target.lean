import Mathlib

abbrev ThreeSplythoffPosition := ℕ × ℕ

def threeSplythoffSorted (x y : ℕ) : ThreeSplythoffPosition :=
  (min x y, max x y)

def threeSplythoffMove (p q : ThreeSplythoffPosition) : Prop :=
  (∃ x : ℕ, x < p.1 ∧ q = threeSplythoffSorted x p.2) ∨
  (∃ y : ℕ, y < p.2 ∧ q = threeSplythoffSorted p.1 y) ∨
  (∃ r s : ℕ,
    0 < r ∧ r ≤ p.1 ∧ 0 < s ∧ s ≤ p.2 ∧ r < s + 3 ∧ s < r + 3 ∧
    (q = threeSplythoffSorted (p.1 - r) (p.2 - s) ∨
      ((r = p.1 ∨ s = p.2) ∧ 0 < q.1 ∧ q.1 ≤ q.2 ∧
        q.1 + q.2 = (p.1 - r) + (p.2 - s))))

def threeSplythoffLosingWithin : ℕ → ThreeSplythoffPosition → Prop
  | 0, _ => True
  | n + 1, p =>
      ∀ q : ThreeSplythoffPosition,
        threeSplythoffMove p q → ¬ threeSplythoffLosingWithin n q

def threeSplythoffLosing (p : ThreeSplythoffPosition) : Prop :=
  threeSplythoffLosingWithin (p.1 + p.2) p

def threeSplythoffTable (pos : ℕ → ThreeSplythoffPosition) : Prop :=
  (∀ n : ℕ, (pos n).1 < (pos (n + 1)).1) ∧
  (∀ p : ThreeSplythoffPosition,
    (∃ n : ℕ, pos n = p) ↔ p.1 ≤ p.2 ∧ p ≠ (0, 0) ∧ threeSplythoffLosing p)

def threeSplythoffStep (p q : ThreeSplythoffPosition) : ℤ × ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ), (q.2 : ℤ) - (p.2 : ℤ))

def threeSplythoffFixedWord (word : ℕ → Fin 3)
    (substitution : Fin 3 → List (Fin 3)) : Prop :=
  (∀ c : Fin 3, 0 < (substitution c).length) ∧
  (∃ c : Fin 3, 1 < (substitution c).length) ∧
  (∀ n : ℕ,
    let image := ((List.range n).map word).flatMap substitution
    image = (List.range image.length).map word)

def wishpool_target_prop : Prop :=
  ∃ (pos : ℕ → ThreeSplythoffPosition) (word : ℕ → Fin 3)
    (decode : Fin 3 → ℤ × ℤ) (substitution : Fin 3 → List (Fin 3)),
    threeSplythoffTable pos ∧ Function.Surjective word ∧ Function.Injective decode ∧
    (∀ n : ℕ, decode (word n) = threeSplythoffStep (pos n) (pos (n + 1))) ∧
    threeSplythoffFixedWord word substitution
