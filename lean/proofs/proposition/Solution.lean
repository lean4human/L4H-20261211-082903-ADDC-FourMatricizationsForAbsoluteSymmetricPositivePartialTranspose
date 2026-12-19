import Target

namespace FourMatricizations

private def slot : Matrix (Fin 4) (Fin 4) (Fin 10) :=
  !![0, 1, 2, 3;
     1, 4, 5, 6;
     2, 5, 7, 8;
     3, 6, 8, 9]

private def matricization (spectrum : Fin 10 → ℝ) (p : Fin 10 → Fin 10) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then 2 * spectrum (p (slot i j)) else spectrum (p (slot i j))

private def quad (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

private def Pos (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x, 0 ≤ quad A x

private noncomputable def spectrum : Fin 10 → ℝ :=
  fun i => (![108, 108, 108, 108, 75, 75, 75, 75, 73, 62] i : ℝ) / 867

private theorem spectrum_antitone : Antitone spectrum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try norm_num at hij) <;> norm_num [spectrum]

private theorem spectrum_nonneg : 0 ≤ spectrum 9 := by
  norm_num [spectrum]

private theorem spectrum_sum : ∑ i, spectrum i = 1 := by
  norm_num [Fin.sum_univ_succ, spectrum]

private def checkedFirst : Matrix (Fin 4) (Fin 4) ℝ :=
  !![124, 108, 108, 108;
     108, 216, 75, 75;
     108, 75, 150, 75;
     108, 75, 75, 146]

private def checkedSecond : Matrix (Fin 4) (Fin 4) ℝ :=
  !![124, 75, 108, 108;
     75, 150, 108, 108;
     108, 108, 150, 75;
     108, 108, 75, 146]

private theorem first_positive (x : Fin 4 → ℝ) : 0 ≤ quad checkedFirst x := by
  calc
    _ ≤ ((124 * x 0 + 108 * x 1 + 108 * x 2 + 108 * x 3)^2 / 124 +
        (15120 * x 1 - 2364 * x 2 - 2364 * x 3)^2 / 1874880 +
        (800676 * x 2 - 333324 * x 3)^2 / 12106221120 +
        (31848696 / 800676) * (x 3)^2) := by positivity
    _ = _ := by
      simp [quad, checkedFirst, Fin.sum_univ_succ]
      ring

private theorem second_positive (x : Fin 4 → ℝ) : 0 ≤ quad checkedSecond x := by
  calc
    _ ≤ ((124 * x 0 + 75 * x 1 + 108 * x 2 + 108 * x 3)^2 / 124 +
        (12975 * x 1 + 5292 * x 2 + 5292 * x 3)^2 / 1608900 +
        (499914 * x 2 - 473211 * x 3)^2 / 6486384150 +
        (3069 / 499914) * (x 3)^2) := by positivity
    _ = _ := by
      simp [quad, checkedSecond, Fin.sum_univ_succ]
      ring

private theorem normalized_positive (A : Matrix (Fin 4) (Fin 4) ℝ) (h : Pos A) :
    Pos ((1 / 867 : ℝ) • A) := by
  intro x
  have heq : quad ((1 / 867 : ℝ) • A) x = (1 / 867 : ℝ) * quad A x := by
    simp only [quad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact mul_nonneg (by norm_num) (h x)

private theorem good :
    Pos (matricization spectrum ![9, 2, 1, 0, 3, 4, 5, 6, 7, 8]) ∧
    Pos (matricization spectrum ![9, 2, 1, 0, 3, 4, 6, 5, 7, 8]) ∧
    Pos (matricization spectrum ![9, 5, 1, 0, 4, 3, 2, 6, 7, 8]) ∧
    Pos (matricization spectrum ![9, 6, 1, 0, 4, 3, 2, 5, 7, 8]) := by
  have h₁ : matricization spectrum ![9, 2, 1, 0, 3, 4, 5, 6, 7, 8] =
      (1 / 867 : ℝ) • checkedFirst := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matricization, spectrum, slot, checkedFirst]
  have h₂ : matricization spectrum ![9, 2, 1, 0, 3, 4, 6, 5, 7, 8] =
      (1 / 867 : ℝ) • checkedFirst := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matricization, spectrum, slot, checkedFirst]
  have h₃ : matricization spectrum ![9, 5, 1, 0, 4, 3, 2, 6, 7, 8] =
      (1 / 867 : ℝ) • checkedSecond := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matricization, spectrum, slot, checkedSecond]
  have h₄ : matricization spectrum ![9, 6, 1, 0, 4, 3, 2, 5, 7, 8] =
      (1 / 867 : ℝ) • checkedSecond := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matricization, spectrum, slot, checkedSecond]
  rw [h₁, h₂, h₃, h₄]
  exact ⟨normalized_positive _ first_positive, normalized_positive _ first_positive,
    normalized_positive _ second_positive, normalized_positive _ second_positive⟩

private def otherOrder : Fin 10 → Fin 10 :=
  ![9, 8, 1, 0, 4, 3, 2, 5, 6, 7]

private def otherPerm : Equiv.Perm (Fin 10) where
  toFun := otherOrder
  invFun := ![3, 2, 6, 5, 4, 7, 8, 9, 1, 0]
  left_inv := by decide
  right_inv := by decide

private def testVector : Fin 4 → ℝ := ![-59, -39, 47, 47]

private theorem bad : quad (matricization spectrum otherPerm) testVector = -2 / 867 := by
  norm_num [quad, matricization, spectrum, slot, otherPerm, otherOrder, testVector,
    Fin.sum_univ_succ]

end FourMatricizations

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  open FourMatricizations in
    have hAll := (h spectrum spectrum_antitone spectrum_nonneg spectrum_sum).2 good
    have hNonneg := hAll otherPerm testVector
    change 0 ≤ quad (matricization spectrum otherPerm) testVector at hNonneg
    rw [bad] at hNonneg
    norm_num at hNonneg
