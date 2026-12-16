import Target

def closeRemoval (r s : ℕ) : Prop := r < s + 3 ∧ s < r + 3
instance (r s : ℕ) : Decidable (closeRemoval r s) := by
  unfold closeRemoval
  infer_instance

def doubleTo (p : ℕ × ℕ) (a b : ℕ) : Prop :=
  a < p.1 ∧ b < p.2 ∧ closeRemoval (p.1 - a) (p.2 - b)
instance (p : ℕ × ℕ) (a b : ℕ) : Decidable (doubleTo p a b) := by
  unfold doubleTo
  infer_instance

def moveArith (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.2 < p.1 ∧ q.1 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  (q.2 = p.1 ∧ q.1 < p.2) ∨
  doubleTo p q.1 q.2 ∨ doubleTo p q.2 q.1 ∨
  (0 < q.1 ∧
    ((0 < p.1 ∧ q.1 + q.2 < p.2 ∧ closeRemoval p.1 (p.2 - (q.1 + q.2))) ∨
     (0 < p.2 ∧ q.1 + q.2 < p.1 ∧ closeRemoval (p.1 - (q.1 + q.2)) p.2)))

instance (p q : ℕ × ℕ) : Decidable (moveArith p q) := by
  unfold moveArith
  infer_instance

theorem sorted_eq_iff {a b : ℕ} {q : ℕ × ℕ} (hq : q.1 ≤ q.2) :
    q = threeSplythoffSorted a b ↔
      (q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a) := by
  rcases q with ⟨x, y⟩
  unfold threeSplythoffSorted
  simp only [Prod.mk.injEq] at *
  omega

theorem moveArith_iff (p q : ℕ × ℕ) (hq : q.1 ≤ q.2) :
    threeSplythoffMove p q ↔ moveArith p q := by
  unfold threeSplythoffMove moveArith doubleTo closeRemoval
  simp_rw [sorted_eq_iff hq]
  constructor
  · rintro (⟨x, hx, ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩⟩ |
      ⟨y, hy, ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩⟩ |
      ⟨r, s, hr0, hr, hs0, hs, hrs, hsr,
        (⟨hqa, hqb⟩ | ⟨hqa, hqb⟩) | ⟨hclear, hq0, hqOrder, hsum⟩⟩)
    · exact Or.inl ⟨hqa ▸ hx, hqb⟩
    · exact Or.inr (Or.inl ⟨hqb ▸ hx, hqa⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hqa, hqb ▸ hy⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hqb, hqa ▸ hy⟩)))
    · right; right; right; right; left
      refine ⟨by omega, by omega, by omega, by omega⟩
    · right; right; right; right; right; left
      refine ⟨by omega, by omega, by omega, by omega⟩
    · right; right; right; right; right; right
      refine ⟨hq0, ?_⟩
      rcases hclear with hrClear | hsClear
      · left
        refine ⟨by omega, by omega, by omega, by omega⟩
      · right
        refine ⟨by omega, by omega, by omega, by omega⟩
  · rintro (h1 | h2 | h3 | h4 | h5 | h6 | ⟨hq0, h7 | h8⟩)
    · exact Or.inl ⟨q.1, h1.1, Or.inl ⟨rfl, h1.2⟩⟩
    · exact Or.inl ⟨q.2, h2.1, Or.inr ⟨h2.2, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨q.2, h3.2, Or.inl ⟨h3.1, rfl⟩⟩)
    · exact Or.inr (Or.inl ⟨q.1, h4.2, Or.inr ⟨rfl, h4.1⟩⟩)
    · exact Or.inr (Or.inr ⟨p.1 - q.1, p.2 - q.2, by omega, by omega, by omega,
        by omega, h5.2.2.1, h5.2.2.2, Or.inl (Or.inl ⟨by omega, by omega⟩)⟩)
    · exact Or.inr (Or.inr ⟨p.1 - q.2, p.2 - q.1, by omega, by omega, by omega,
        by omega, h6.2.2.1, h6.2.2.2, Or.inl (Or.inr ⟨by omega, by omega⟩)⟩)
    · exact Or.inr (Or.inr ⟨p.1, p.2 - (q.1 + q.2), by omega, by omega, by omega,
        by omega, h7.2.2.1, h7.2.2.2, Or.inr ⟨Or.inl rfl, hq0, hq, by omega⟩⟩)
    · exact Or.inr (Or.inr ⟨p.1 - (q.1 + q.2), p.2, by omega, by omega, by omega,
        by omega, h8.2.2.1, h8.2.2.2, Or.inr ⟨Or.inr rfl, hq0, hq, by omega⟩⟩)

theorem move_order_and_sum {p q : ℕ × ℕ} (h : threeSplythoffMove p q) :
    q.1 ≤ q.2 ∧ q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ |
    ⟨r, s, hr0, hr, hs0, hs, _, _, rfl | ⟨_, _, hq, heq⟩⟩
  all_goals try simp only [threeSplythoffSorted] at *
  all_goals omega

def losingCertificate : List (ℕ × ℕ) := [(0,0), (1,4), (2,10), (3,18), (5,23), (6,30)]

def certNoMove (p : ℕ × ℕ) : Bool :=
  losingCertificate.all (fun q => !decide (moveArith p q))

theorem certChecked : ∀ a b : Fin 37, a.val ≤ b.val → a.val + b.val ≤ 36 →
    ((a.val, b.val) ∈ losingCertificate ↔ certNoMove (a.val, b.val) = true) := by
  decide

theorem certNoMove_spec (p : ℕ × ℕ) :
    certNoMove p = true ↔ ∀ q ∈ losingCertificate, ¬ moveArith p q := by
  simp [certNoMove, List.all_eq_true]

theorem certificate_sound (n : ℕ) (p : ℕ × ℕ) (hs : p.1 ≤ p.2)
    (h36 : p.1 + p.2 ≤ 36) (hn : p.1 + p.2 ≤ n) :
    threeSplythoffLosingWithin n p ↔ p ∈ losingCertificate := by
  induction n generalizing p with
  | zero =>
    obtain ⟨a,b⟩ := p
    change a + b ≤ 0 at hn
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    simp [threeSplythoffLosingWithin, losingCertificate]
  | succ n ih =>
    have hc := certChecked (⟨p.1, by omega⟩ : Fin 37) (⟨p.2, by omega⟩ : Fin 37) hs h36
    have hc' := hc.trans (certNoMove_spec p)
    rw [hc']
    constructor
    · intro h q hq hm
      obtain ⟨hSorted, hSum⟩ := move_order_and_sum
        ((moveArith_iff p q (by
          have hOrder : ∀ z ∈ losingCertificate, z.1 ≤ z.2 := by
            simp [losingCertificate]
          exact hOrder q hq)).mpr hm)
      have hmove := (moveArith_iff p q hSorted).mpr hm
      exact (h q hmove) ((ih q hSorted (by omega) (by omega)).mpr hq)
    · intro h q hmove hLose
      obtain ⟨hSorted, hSum⟩ := move_order_and_sum hmove
      exact h q ((ih q hSorted (by omega) (by omega)).mp hLose)
        ((moveArith_iff p q hSorted).mp hmove)

theorem noFour {y : ℕ} (hy : 4 ≤ y) :
    ¬ threeSplythoffLosing (4, y) := by
  intro h
  have hp : threeSplythoffMove (4, y) (1, 4) := by
    exact Or.inr (Or.inl ⟨1, by omega, by rfl⟩)
  have hc : (1, 4) ∈ losingCertificate := by decide
  have hs : threeSplythoffLosingWithin (4 + y - 1) (1, 4) :=
    (certificate_sound _ (1, 4) (by decide) (by decide) (by dsimp; omega)).mpr hc
  unfold threeSplythoffLosing at h
  change threeSplythoffLosingWithin (4 + y) (4, y) at h
  rw [show 4 + y = (4 + y - 1) + 1 by omega] at h
  exact h (1, 4) hp hs

theorem posAdjacent {pos : ℕ → ℕ × ℕ} (hMono : StrictMono (fun i => (pos i).1)) {i j : ℕ}
    (hOrder : (pos i).1 < (pos j).1)
    (hGap : ∀ n, (pos i).1 < (pos n).1 → (pos n).1 < (pos j).1 → False) :
    j = i + 1 := by
  have hij : i < j := hMono.lt_iff_lt.mp hOrder
  by_contra hDist
  have hNext : i + 1 < j := by omega
  exact hGap (i + 1) (hMono (by omega)) (hMono hNext)

theorem certLosing (p : ℕ × ℕ) (hs : p.1 ≤ p.2) (hb : p.1 + p.2 ≤ 36)
    (hc : p ∈ losingCertificate) : threeSplythoffLosing p :=
  (certificate_sound _ p hs hb le_rfl).mpr hc

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨pos, word, decode, sub, hTable, hSurj, hInj, hSteps, hFixed⟩
  have hMono : StrictMono (fun n => (pos n).1) := strictMono_nat_of_lt_succ hTable.1
  have hFour (n : ℕ) : (pos n).1 ≠ 4 := by
    intro he
    have ht := (hTable.2 (pos n)).mp ⟨n, rfl⟩
    have hpair : pos n = (4, (pos n).2) := Prod.ext he rfl
    have hsorted : 4 ≤ (pos n).2 := he ▸ ht.1
    exact noFour hsorted (hpair ▸ ht.2.2)
  obtain ⟨i₁, hi₁⟩ := (hTable.2 (1, 4)).mpr
    ⟨by decide, by decide, certLosing _ (by decide) (by decide) (by decide)⟩
  obtain ⟨i₂, hi₂⟩ := (hTable.2 (2, 10)).mpr
    ⟨by decide, by decide, certLosing _ (by decide) (by decide) (by decide)⟩
  obtain ⟨i₃, hi₃⟩ := (hTable.2 (3, 18)).mpr
    ⟨by decide, by decide, certLosing _ (by decide) (by decide) (by decide)⟩
  obtain ⟨i₄, hi₄⟩ := (hTable.2 (5, 23)).mpr
    ⟨by decide, by decide, certLosing _ (by decide) (by decide) (by decide)⟩
  obtain ⟨i₅, hi₅⟩ := (hTable.2 (6, 30)).mpr
    ⟨by decide, by decide, certLosing _ (by decide) (by decide) (by decide)⟩
  have h12 : i₂ = i₁ + 1 := posAdjacent hMono (by simp [hi₁, hi₂]) (by
    intro n hl hu
    simp only [hi₁, hi₂] at hl hu
    omega)
  have h23 : i₃ = i₂ + 1 := posAdjacent hMono (by simp [hi₂, hi₃]) (by
    intro n hl hu
    simp only [hi₂, hi₃] at hl hu
    omega)
  have h34 : i₄ = i₃ + 1 := posAdjacent hMono (by simp [hi₃, hi₄]) (by
    intro n hl hu
    simp only [hi₃, hi₄] at hl hu
    exact hFour n (by omega))
  have h45 : i₅ = i₄ + 1 := posAdjacent hMono (by simp [hi₄, hi₅]) (by
    intro n hl hu
    simp only [hi₄, hi₅] at hl hu
    omega)
  have hd₁ := hSteps i₁
  have hd₂ := hSteps i₂
  have hd₃ := hSteps i₃
  have hd₄ := hSteps i₄
  rw [← h12, hi₁, hi₂] at hd₁
  rw [← h23, hi₂, hi₃] at hd₂
  rw [← h34, hi₃, hi₄] at hd₃
  rw [← h45, hi₄, hi₅] at hd₄
  norm_num [threeSplythoffStep] at hd₁ hd₂ hd₃ hd₄
  let labels : Fin 4 → Fin 3 := ![word i₁, word i₂, word i₃, word i₄]
  have hDistinct : Function.Injective labels := by
    intro i j h
    have hh := congrArg decode h
    fin_cases i <;> fin_cases j <;>
      simp [labels, hd₁, hd₂, hd₃, hd₄] at hh ⊢
  have hCard := Fintype.card_le_of_injective labels hDistinct
  norm_num at hCard
