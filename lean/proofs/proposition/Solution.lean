import Target
import Mathlib
import HankelCertificates

open SobolewskiUlasHankelDecreasing
open HankelCertificates

private def hankel (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => digitSum (i.val + j.val)

private def matrixFromRows (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (rows[i.val]?.getD [])[j.val]?.getD 0

private theorem determinant_from_certificate {n : ℕ}
    (A X Y : Matrix (Fin n) (Fin n) ℤ)
    (hXY : X * Y = 1) (htri : (A * X).IsUpperTriangular) :
    A.det.natAbs = (∏ i, (A * X) i i).natAbs := by
  have hunit : X.det.natAbs * Y.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, hXY, Matrix.det_one]
    rfl
  have hX : X.det.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨Y.det.natAbs, hunit.symm⟩
  calc
    A.det.natAbs = (A * X).det.natAbs := by
      rw [Matrix.det_mul, Int.natAbs_mul, hX, Nat.mul_one]
    _ = (∏ i, (A * X) i i).natAbs := by
      rw [Matrix.det_of_isUpperTriangular htri]

private def X39 := matrixFromRows 39 change39
private def Y39 := matrixFromRows 39 inverse39
private def X40 := matrixFromRows 40 change40
private def Y40 := matrixFromRows 40 inverse40


private theorem inverse39Row0 (j : Fin 39) :
    (X39 * Y39) 0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row0 (j : Fin 39) :
    j < (0 : Fin 39) → (hankel 39 * X39) 0 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row1 (j : Fin 39) :
    (X39 * Y39) 1 j = if j = 1 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row1 (j : Fin 39) :
    j < (1 : Fin 39) → (hankel 39 * X39) 1 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row2 (j : Fin 39) :
    (X39 * Y39) 2 j = if j = 2 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row2 (j : Fin 39) :
    j < (2 : Fin 39) → (hankel 39 * X39) 2 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row3 (j : Fin 39) :
    (X39 * Y39) 3 j = if j = 3 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row3 (j : Fin 39) :
    j < (3 : Fin 39) → (hankel 39 * X39) 3 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row4 (j : Fin 39) :
    (X39 * Y39) 4 j = if j = 4 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row4 (j : Fin 39) :
    j < (4 : Fin 39) → (hankel 39 * X39) 4 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row5 (j : Fin 39) :
    (X39 * Y39) 5 j = if j = 5 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row5 (j : Fin 39) :
    j < (5 : Fin 39) → (hankel 39 * X39) 5 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row6 (j : Fin 39) :
    (X39 * Y39) 6 j = if j = 6 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row6 (j : Fin 39) :
    j < (6 : Fin 39) → (hankel 39 * X39) 6 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row7 (j : Fin 39) :
    (X39 * Y39) 7 j = if j = 7 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row7 (j : Fin 39) :
    j < (7 : Fin 39) → (hankel 39 * X39) 7 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row8 (j : Fin 39) :
    (X39 * Y39) 8 j = if j = 8 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row8 (j : Fin 39) :
    j < (8 : Fin 39) → (hankel 39 * X39) 8 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row9 (j : Fin 39) :
    (X39 * Y39) 9 j = if j = 9 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row9 (j : Fin 39) :
    j < (9 : Fin 39) → (hankel 39 * X39) 9 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row10 (j : Fin 39) :
    (X39 * Y39) 10 j = if j = 10 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row10 (j : Fin 39) :
    j < (10 : Fin 39) → (hankel 39 * X39) 10 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row11 (j : Fin 39) :
    (X39 * Y39) 11 j = if j = 11 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row11 (j : Fin 39) :
    j < (11 : Fin 39) → (hankel 39 * X39) 11 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row12 (j : Fin 39) :
    (X39 * Y39) 12 j = if j = 12 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row12 (j : Fin 39) :
    j < (12 : Fin 39) → (hankel 39 * X39) 12 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row13 (j : Fin 39) :
    (X39 * Y39) 13 j = if j = 13 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row13 (j : Fin 39) :
    j < (13 : Fin 39) → (hankel 39 * X39) 13 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row14 (j : Fin 39) :
    (X39 * Y39) 14 j = if j = 14 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row14 (j : Fin 39) :
    j < (14 : Fin 39) → (hankel 39 * X39) 14 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row15 (j : Fin 39) :
    (X39 * Y39) 15 j = if j = 15 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row15 (j : Fin 39) :
    j < (15 : Fin 39) → (hankel 39 * X39) 15 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row16 (j : Fin 39) :
    (X39 * Y39) 16 j = if j = 16 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row16 (j : Fin 39) :
    j < (16 : Fin 39) → (hankel 39 * X39) 16 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row17 (j : Fin 39) :
    (X39 * Y39) 17 j = if j = 17 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row17 (j : Fin 39) :
    j < (17 : Fin 39) → (hankel 39 * X39) 17 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row18 (j : Fin 39) :
    (X39 * Y39) 18 j = if j = 18 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row18 (j : Fin 39) :
    j < (18 : Fin 39) → (hankel 39 * X39) 18 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row19 (j : Fin 39) :
    (X39 * Y39) 19 j = if j = 19 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row19 (j : Fin 39) :
    j < (19 : Fin 39) → (hankel 39 * X39) 19 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row20 (j : Fin 39) :
    (X39 * Y39) 20 j = if j = 20 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row20 (j : Fin 39) :
    j < (20 : Fin 39) → (hankel 39 * X39) 20 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row21 (j : Fin 39) :
    (X39 * Y39) 21 j = if j = 21 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row21 (j : Fin 39) :
    j < (21 : Fin 39) → (hankel 39 * X39) 21 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row22 (j : Fin 39) :
    (X39 * Y39) 22 j = if j = 22 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row22 (j : Fin 39) :
    j < (22 : Fin 39) → (hankel 39 * X39) 22 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row23 (j : Fin 39) :
    (X39 * Y39) 23 j = if j = 23 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row23 (j : Fin 39) :
    j < (23 : Fin 39) → (hankel 39 * X39) 23 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row24 (j : Fin 39) :
    (X39 * Y39) 24 j = if j = 24 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row24 (j : Fin 39) :
    j < (24 : Fin 39) → (hankel 39 * X39) 24 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row25 (j : Fin 39) :
    (X39 * Y39) 25 j = if j = 25 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row25 (j : Fin 39) :
    j < (25 : Fin 39) → (hankel 39 * X39) 25 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row26 (j : Fin 39) :
    (X39 * Y39) 26 j = if j = 26 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row26 (j : Fin 39) :
    j < (26 : Fin 39) → (hankel 39 * X39) 26 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row27 (j : Fin 39) :
    (X39 * Y39) 27 j = if j = 27 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row27 (j : Fin 39) :
    j < (27 : Fin 39) → (hankel 39 * X39) 27 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row28 (j : Fin 39) :
    (X39 * Y39) 28 j = if j = 28 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row28 (j : Fin 39) :
    j < (28 : Fin 39) → (hankel 39 * X39) 28 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row29 (j : Fin 39) :
    (X39 * Y39) 29 j = if j = 29 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row29 (j : Fin 39) :
    j < (29 : Fin 39) → (hankel 39 * X39) 29 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row30 (j : Fin 39) :
    (X39 * Y39) 30 j = if j = 30 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row30 (j : Fin 39) :
    j < (30 : Fin 39) → (hankel 39 * X39) 30 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row31 (j : Fin 39) :
    (X39 * Y39) 31 j = if j = 31 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row31 (j : Fin 39) :
    j < (31 : Fin 39) → (hankel 39 * X39) 31 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row32 (j : Fin 39) :
    (X39 * Y39) 32 j = if j = 32 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row32 (j : Fin 39) :
    j < (32 : Fin 39) → (hankel 39 * X39) 32 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row33 (j : Fin 39) :
    (X39 * Y39) 33 j = if j = 33 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row33 (j : Fin 39) :
    j < (33 : Fin 39) → (hankel 39 * X39) 33 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row34 (j : Fin 39) :
    (X39 * Y39) 34 j = if j = 34 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row34 (j : Fin 39) :
    j < (34 : Fin 39) → (hankel 39 * X39) 34 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row35 (j : Fin 39) :
    (X39 * Y39) 35 j = if j = 35 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row35 (j : Fin 39) :
    j < (35 : Fin 39) → (hankel 39 * X39) 35 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row36 (j : Fin 39) :
    (X39 * Y39) 36 j = if j = 36 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row36 (j : Fin 39) :
    j < (36 : Fin 39) → (hankel 39 * X39) 36 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row37 (j : Fin 39) :
    (X39 * Y39) 37 j = if j = 37 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row37 (j : Fin 39) :
    j < (37 : Fin 39) → (hankel 39 * X39) 37 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39Row38 (j : Fin 39) :
    (X39 * Y39) 38 j = if j = 38 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular39Row38 (j : Fin 39) :
    j < (38 : Fin 39) → (hankel 39 * X39) 38 j = 0 := by
  fin_cases j <;> decide

private theorem inverse39_correct : X39 * Y39 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  fin_cases i
  · simpa [eq_comm] using inverse39Row0 j
  · simpa [eq_comm] using inverse39Row1 j
  · simpa [eq_comm] using inverse39Row2 j
  · simpa [eq_comm] using inverse39Row3 j
  · simpa [eq_comm] using inverse39Row4 j
  · simpa [eq_comm] using inverse39Row5 j
  · simpa [eq_comm] using inverse39Row6 j
  · simpa [eq_comm] using inverse39Row7 j
  · simpa [eq_comm] using inverse39Row8 j
  · simpa [eq_comm] using inverse39Row9 j
  · simpa [eq_comm] using inverse39Row10 j
  · simpa [eq_comm] using inverse39Row11 j
  · simpa [eq_comm] using inverse39Row12 j
  · simpa [eq_comm] using inverse39Row13 j
  · simpa [eq_comm] using inverse39Row14 j
  · simpa [eq_comm] using inverse39Row15 j
  · simpa [eq_comm] using inverse39Row16 j
  · simpa [eq_comm] using inverse39Row17 j
  · simpa [eq_comm] using inverse39Row18 j
  · simpa [eq_comm] using inverse39Row19 j
  · simpa [eq_comm] using inverse39Row20 j
  · simpa [eq_comm] using inverse39Row21 j
  · simpa [eq_comm] using inverse39Row22 j
  · simpa [eq_comm] using inverse39Row23 j
  · simpa [eq_comm] using inverse39Row24 j
  · simpa [eq_comm] using inverse39Row25 j
  · simpa [eq_comm] using inverse39Row26 j
  · simpa [eq_comm] using inverse39Row27 j
  · simpa [eq_comm] using inverse39Row28 j
  · simpa [eq_comm] using inverse39Row29 j
  · simpa [eq_comm] using inverse39Row30 j
  · simpa [eq_comm] using inverse39Row31 j
  · simpa [eq_comm] using inverse39Row32 j
  · simpa [eq_comm] using inverse39Row33 j
  · simpa [eq_comm] using inverse39Row34 j
  · simpa [eq_comm] using inverse39Row35 j
  · simpa [eq_comm] using inverse39Row36 j
  · simpa [eq_comm] using inverse39Row37 j
  · simpa [eq_comm] using inverse39Row38 j

private theorem triangular39_correct : (hankel 39 * X39).IsUpperTriangular := by
  change ∀ i j : Fin 39, j < i → (hankel 39 * X39) i j = 0
  intro i j
  fin_cases i
  · exact triangular39Row0 j
  · exact triangular39Row1 j
  · exact triangular39Row2 j
  · exact triangular39Row3 j
  · exact triangular39Row4 j
  · exact triangular39Row5 j
  · exact triangular39Row6 j
  · exact triangular39Row7 j
  · exact triangular39Row8 j
  · exact triangular39Row9 j
  · exact triangular39Row10 j
  · exact triangular39Row11 j
  · exact triangular39Row12 j
  · exact triangular39Row13 j
  · exact triangular39Row14 j
  · exact triangular39Row15 j
  · exact triangular39Row16 j
  · exact triangular39Row17 j
  · exact triangular39Row18 j
  · exact triangular39Row19 j
  · exact triangular39Row20 j
  · exact triangular39Row21 j
  · exact triangular39Row22 j
  · exact triangular39Row23 j
  · exact triangular39Row24 j
  · exact triangular39Row25 j
  · exact triangular39Row26 j
  · exact triangular39Row27 j
  · exact triangular39Row28 j
  · exact triangular39Row29 j
  · exact triangular39Row30 j
  · exact triangular39Row31 j
  · exact triangular39Row32 j
  · exact triangular39Row33 j
  · exact triangular39Row34 j
  · exact triangular39Row35 j
  · exact triangular39Row36 j
  · exact triangular39Row37 j
  · exact triangular39Row38 j

private def diag39 (i : Fin 39) : ℤ := if i = 0 then 48 else if i = 1 then 3 else if i = 2 then 3 else 1

private theorem diag39_correct (i : Fin 39) : (hankel 39 * X39) i i = diag39 i := by
  fin_cases i <;> decide

private theorem abs39 : absoluteH 39 = 432 := by
  change (hankel 39).det.natAbs = 432
  rw [determinant_from_certificate (hankel 39) X39 Y39
    inverse39_correct triangular39_correct]
  simp_rw [diag39_correct]
  decide

private theorem inverse40Row0 (j : Fin 40) :
    (X40 * Y40) 0 j = if j = 0 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row0 (j : Fin 40) :
    j < (0 : Fin 40) → (hankel 40 * X40) 0 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row1 (j : Fin 40) :
    (X40 * Y40) 1 j = if j = 1 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row1 (j : Fin 40) :
    j < (1 : Fin 40) → (hankel 40 * X40) 1 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row2 (j : Fin 40) :
    (X40 * Y40) 2 j = if j = 2 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row2 (j : Fin 40) :
    j < (2 : Fin 40) → (hankel 40 * X40) 2 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row3 (j : Fin 40) :
    (X40 * Y40) 3 j = if j = 3 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row3 (j : Fin 40) :
    j < (3 : Fin 40) → (hankel 40 * X40) 3 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row4 (j : Fin 40) :
    (X40 * Y40) 4 j = if j = 4 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row4 (j : Fin 40) :
    j < (4 : Fin 40) → (hankel 40 * X40) 4 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row5 (j : Fin 40) :
    (X40 * Y40) 5 j = if j = 5 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row5 (j : Fin 40) :
    j < (5 : Fin 40) → (hankel 40 * X40) 5 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row6 (j : Fin 40) :
    (X40 * Y40) 6 j = if j = 6 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row6 (j : Fin 40) :
    j < (6 : Fin 40) → (hankel 40 * X40) 6 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row7 (j : Fin 40) :
    (X40 * Y40) 7 j = if j = 7 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row7 (j : Fin 40) :
    j < (7 : Fin 40) → (hankel 40 * X40) 7 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row8 (j : Fin 40) :
    (X40 * Y40) 8 j = if j = 8 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row8 (j : Fin 40) :
    j < (8 : Fin 40) → (hankel 40 * X40) 8 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row9 (j : Fin 40) :
    (X40 * Y40) 9 j = if j = 9 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row9 (j : Fin 40) :
    j < (9 : Fin 40) → (hankel 40 * X40) 9 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row10 (j : Fin 40) :
    (X40 * Y40) 10 j = if j = 10 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row10 (j : Fin 40) :
    j < (10 : Fin 40) → (hankel 40 * X40) 10 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row11 (j : Fin 40) :
    (X40 * Y40) 11 j = if j = 11 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row11 (j : Fin 40) :
    j < (11 : Fin 40) → (hankel 40 * X40) 11 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row12 (j : Fin 40) :
    (X40 * Y40) 12 j = if j = 12 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row12 (j : Fin 40) :
    j < (12 : Fin 40) → (hankel 40 * X40) 12 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row13 (j : Fin 40) :
    (X40 * Y40) 13 j = if j = 13 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row13 (j : Fin 40) :
    j < (13 : Fin 40) → (hankel 40 * X40) 13 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row14 (j : Fin 40) :
    (X40 * Y40) 14 j = if j = 14 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row14 (j : Fin 40) :
    j < (14 : Fin 40) → (hankel 40 * X40) 14 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row15 (j : Fin 40) :
    (X40 * Y40) 15 j = if j = 15 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row15 (j : Fin 40) :
    j < (15 : Fin 40) → (hankel 40 * X40) 15 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row16 (j : Fin 40) :
    (X40 * Y40) 16 j = if j = 16 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row16 (j : Fin 40) :
    j < (16 : Fin 40) → (hankel 40 * X40) 16 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row17 (j : Fin 40) :
    (X40 * Y40) 17 j = if j = 17 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row17 (j : Fin 40) :
    j < (17 : Fin 40) → (hankel 40 * X40) 17 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row18 (j : Fin 40) :
    (X40 * Y40) 18 j = if j = 18 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row18 (j : Fin 40) :
    j < (18 : Fin 40) → (hankel 40 * X40) 18 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row19 (j : Fin 40) :
    (X40 * Y40) 19 j = if j = 19 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row19 (j : Fin 40) :
    j < (19 : Fin 40) → (hankel 40 * X40) 19 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row20 (j : Fin 40) :
    (X40 * Y40) 20 j = if j = 20 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row20 (j : Fin 40) :
    j < (20 : Fin 40) → (hankel 40 * X40) 20 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row21 (j : Fin 40) :
    (X40 * Y40) 21 j = if j = 21 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row21 (j : Fin 40) :
    j < (21 : Fin 40) → (hankel 40 * X40) 21 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row22 (j : Fin 40) :
    (X40 * Y40) 22 j = if j = 22 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row22 (j : Fin 40) :
    j < (22 : Fin 40) → (hankel 40 * X40) 22 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row23 (j : Fin 40) :
    (X40 * Y40) 23 j = if j = 23 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row23 (j : Fin 40) :
    j < (23 : Fin 40) → (hankel 40 * X40) 23 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row24 (j : Fin 40) :
    (X40 * Y40) 24 j = if j = 24 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row24 (j : Fin 40) :
    j < (24 : Fin 40) → (hankel 40 * X40) 24 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row25 (j : Fin 40) :
    (X40 * Y40) 25 j = if j = 25 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row25 (j : Fin 40) :
    j < (25 : Fin 40) → (hankel 40 * X40) 25 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row26 (j : Fin 40) :
    (X40 * Y40) 26 j = if j = 26 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row26 (j : Fin 40) :
    j < (26 : Fin 40) → (hankel 40 * X40) 26 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row27 (j : Fin 40) :
    (X40 * Y40) 27 j = if j = 27 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row27 (j : Fin 40) :
    j < (27 : Fin 40) → (hankel 40 * X40) 27 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row28 (j : Fin 40) :
    (X40 * Y40) 28 j = if j = 28 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row28 (j : Fin 40) :
    j < (28 : Fin 40) → (hankel 40 * X40) 28 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row29 (j : Fin 40) :
    (X40 * Y40) 29 j = if j = 29 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row29 (j : Fin 40) :
    j < (29 : Fin 40) → (hankel 40 * X40) 29 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row30 (j : Fin 40) :
    (X40 * Y40) 30 j = if j = 30 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row30 (j : Fin 40) :
    j < (30 : Fin 40) → (hankel 40 * X40) 30 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row31 (j : Fin 40) :
    (X40 * Y40) 31 j = if j = 31 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row31 (j : Fin 40) :
    j < (31 : Fin 40) → (hankel 40 * X40) 31 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row32 (j : Fin 40) :
    (X40 * Y40) 32 j = if j = 32 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row32 (j : Fin 40) :
    j < (32 : Fin 40) → (hankel 40 * X40) 32 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row33 (j : Fin 40) :
    (X40 * Y40) 33 j = if j = 33 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row33 (j : Fin 40) :
    j < (33 : Fin 40) → (hankel 40 * X40) 33 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row34 (j : Fin 40) :
    (X40 * Y40) 34 j = if j = 34 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row34 (j : Fin 40) :
    j < (34 : Fin 40) → (hankel 40 * X40) 34 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row35 (j : Fin 40) :
    (X40 * Y40) 35 j = if j = 35 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row35 (j : Fin 40) :
    j < (35 : Fin 40) → (hankel 40 * X40) 35 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row36 (j : Fin 40) :
    (X40 * Y40) 36 j = if j = 36 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row36 (j : Fin 40) :
    j < (36 : Fin 40) → (hankel 40 * X40) 36 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row37 (j : Fin 40) :
    (X40 * Y40) 37 j = if j = 37 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row37 (j : Fin 40) :
    j < (37 : Fin 40) → (hankel 40 * X40) 37 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row38 (j : Fin 40) :
    (X40 * Y40) 38 j = if j = 38 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row38 (j : Fin 40) :
    j < (38 : Fin 40) → (hankel 40 * X40) 38 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40Row39 (j : Fin 40) :
    (X40 * Y40) 39 j = if j = 39 then 1 else 0 := by
  fin_cases j <;> decide

private theorem triangular40Row39 (j : Fin 40) :
    j < (39 : Fin 40) → (hankel 40 * X40) 39 j = 0 := by
  fin_cases j <;> decide

private theorem inverse40_correct : X40 * Y40 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  fin_cases i
  · simpa [eq_comm] using inverse40Row0 j
  · simpa [eq_comm] using inverse40Row1 j
  · simpa [eq_comm] using inverse40Row2 j
  · simpa [eq_comm] using inverse40Row3 j
  · simpa [eq_comm] using inverse40Row4 j
  · simpa [eq_comm] using inverse40Row5 j
  · simpa [eq_comm] using inverse40Row6 j
  · simpa [eq_comm] using inverse40Row7 j
  · simpa [eq_comm] using inverse40Row8 j
  · simpa [eq_comm] using inverse40Row9 j
  · simpa [eq_comm] using inverse40Row10 j
  · simpa [eq_comm] using inverse40Row11 j
  · simpa [eq_comm] using inverse40Row12 j
  · simpa [eq_comm] using inverse40Row13 j
  · simpa [eq_comm] using inverse40Row14 j
  · simpa [eq_comm] using inverse40Row15 j
  · simpa [eq_comm] using inverse40Row16 j
  · simpa [eq_comm] using inverse40Row17 j
  · simpa [eq_comm] using inverse40Row18 j
  · simpa [eq_comm] using inverse40Row19 j
  · simpa [eq_comm] using inverse40Row20 j
  · simpa [eq_comm] using inverse40Row21 j
  · simpa [eq_comm] using inverse40Row22 j
  · simpa [eq_comm] using inverse40Row23 j
  · simpa [eq_comm] using inverse40Row24 j
  · simpa [eq_comm] using inverse40Row25 j
  · simpa [eq_comm] using inverse40Row26 j
  · simpa [eq_comm] using inverse40Row27 j
  · simpa [eq_comm] using inverse40Row28 j
  · simpa [eq_comm] using inverse40Row29 j
  · simpa [eq_comm] using inverse40Row30 j
  · simpa [eq_comm] using inverse40Row31 j
  · simpa [eq_comm] using inverse40Row32 j
  · simpa [eq_comm] using inverse40Row33 j
  · simpa [eq_comm] using inverse40Row34 j
  · simpa [eq_comm] using inverse40Row35 j
  · simpa [eq_comm] using inverse40Row36 j
  · simpa [eq_comm] using inverse40Row37 j
  · simpa [eq_comm] using inverse40Row38 j
  · simpa [eq_comm] using inverse40Row39 j

private theorem triangular40_correct : (hankel 40 * X40).IsUpperTriangular := by
  change ∀ i j : Fin 40, j < i → (hankel 40 * X40) i j = 0
  intro i j
  fin_cases i
  · exact triangular40Row0 j
  · exact triangular40Row1 j
  · exact triangular40Row2 j
  · exact triangular40Row3 j
  · exact triangular40Row4 j
  · exact triangular40Row5 j
  · exact triangular40Row6 j
  · exact triangular40Row7 j
  · exact triangular40Row8 j
  · exact triangular40Row9 j
  · exact triangular40Row10 j
  · exact triangular40Row11 j
  · exact triangular40Row12 j
  · exact triangular40Row13 j
  · exact triangular40Row14 j
  · exact triangular40Row15 j
  · exact triangular40Row16 j
  · exact triangular40Row17 j
  · exact triangular40Row18 j
  · exact triangular40Row19 j
  · exact triangular40Row20 j
  · exact triangular40Row21 j
  · exact triangular40Row22 j
  · exact triangular40Row23 j
  · exact triangular40Row24 j
  · exact triangular40Row25 j
  · exact triangular40Row26 j
  · exact triangular40Row27 j
  · exact triangular40Row28 j
  · exact triangular40Row29 j
  · exact triangular40Row30 j
  · exact triangular40Row31 j
  · exact triangular40Row32 j
  · exact triangular40Row33 j
  · exact triangular40Row34 j
  · exact triangular40Row35 j
  · exact triangular40Row36 j
  · exact triangular40Row37 j
  · exact triangular40Row38 j
  · exact triangular40Row39 j

private def diag40 (i : Fin 40) : ℤ := if i = 0 then 309 else if i = 1 then 3 else 1

private theorem diag40_correct (i : Fin 40) : (hankel 40 * X40) i i = diag40 i := by
  fin_cases i <;> decide

private theorem abs40 : absoluteH 40 = 927 := by
  change (hankel 40).det.natAbs = 927
  rw [determinant_from_certificate (hankel 40) X40 Y40
    inverse40_correct triangular40_correct]
  simp_rw [diag40_correct]
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h' := h 4 39 40 (by decide) (by decide) (by decide)
  rw [abs39, abs40] at h'
  omega
