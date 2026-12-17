import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2

/-!
Advance the odd tail a to the odd part b of 3a+1. If b has not already
descended below n, the exact affine identity forces a near coincidence
of powers in the contracting case. The finite calculation rules this case
out for every initial odd run of length 10 through 512.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2_H2_R1

/-- Descent from the next odd endpoint, restricted to the expanding branch. -/
def H1 : Prop :=
  let T := fun v : Nat => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n k t m a u b : Nat, 2048 < n → 10 ≤ k → n + 1 = 2 ^ k * m → Odd m →
    3 ^ k * m - 1 = 2 ^ t * a → Odd a → t ≤ k → n ≤ a →
    0 < u → 3 * a + 1 = 2 ^ u * b → b % 2 = 1 → n ≤ b →
    2 ^ (k + t + u) ≤ 3 ^ (k + 1) → ∃ j : Nat, Nat.iterate T j b < n

/-- A lower bound for the next power of two above 3^(k+1), independent of the orbit. -/
def H2 : Prop :=
  ∀ k : Nat, 512 < k →
    let B := 3 ^ (k + 1)
    B < (2 ^ k - 2) * 2 ^ (B.log2 + 1 - k)

theorem gap_on_interval :
    ((List.range 503).all fun i =>
      let k := i + 10
      let B := 3 ^ (k + 1)
      decide (B < (2 ^ k - 2) * 2 ^ (B.log2 + 1 - k))) = true := by
  decide +kernel

theorem gap_at (tail : H2) (k : Nat) (hk : 10 ≤ k) :
    3 ^ (k + 1) < (2 ^ k - 2) * 2 ^ ((3 ^ (k + 1)).log2 + 1 - k) := by
  by_cases small : k ≤ 512
  · have hm : k - 10 ∈ List.range 503 := List.mem_range.mpr (by omega)
    have hc := List.all_eq_true.mp gap_on_interval (k - 10) hm
    simpa only [Nat.sub_add_cancel hk, decide_eq_true_eq] using hc
  · exact tail k (by omega)

theorem scale_gap (k w : Nat) (hk : 10 ≤ k) (tail : H2)
    (h : 3 ^ (k + 1) < 2 ^ (k + w)) :
    3 ^ (k + 1) < (2 ^ k - 2) * 2 ^ w := by
  have hpos : 0 < (3 : Nat) ^ (k + 1) := Nat.pow_pos (by decide)
  have hl := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr h
  exact Nat.lt_of_lt_of_le (gap_at tail k hk)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem affine_bound (Q P B d n m b : Nat) (hm : 0 < m) (hd : d ≤ P)
    (hn : n + 1 = Q * m) (hb : P * b + 3 = B * m + d) (hab : n ≤ b) :
    ¬ B < (Q - 2) * P := by
  intro h
  have hmul := Nat.mul_lt_mul_of_pos_right h hm
  have he : ((Q - 2) * P) * m = P * (Q * m) - (2 * P) * m := by
    rw [Nat.sub_mul, Nat.sub_mul]
    congr 1
    ac_rfl
  rw [he, ← hn, Nat.mul_add, Nat.mul_one] at hmul
  have hle := Nat.mul_le_mul_left P hab
  have hm1 := Nat.mul_le_mul_left (2 * P) (show 1 ≤ m by omega)
  rw [Nat.mul_one] at hm1
  omega

theorem even_run (T : Nat → Nat) (he : ∀ x, T (2*x) = x) (v b : Nat) :
    Nat.iterate T v (2^v*b) = b := by
  induction v with
  | zero => simp [Nat.iterate]
  | succ v ih =>
    change Nat.iterate T v (T (2^(v+1)*b)) = b
    rw [Nat.pow_succ, show 2^v*2*b = 2*(2^v*b) by ac_rfl, he, ih]

theorem append_run (T : Nat → Nat) (j l a : Nat) :
    Nat.iterate T (j+l) a = Nat.iterate T j (Nat.iterate T l a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih => exact ih (T a)

theorem main : H1 → H2 →
    OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2.H2 := by
  intro expanding tail n k t m a hn hk hnq hmOdd ha haOdd htk hna
  let T := fun v : Nat => if v % 2 = 0 then v / 2 else (3*v+1)/2
  have hpar : a % 2 = 1 := by obtain ⟨z, hz⟩ := haOdd; omega
  have hm : 0 < m := by obtain ⟨z, hz⟩ := hmOdd; omega
  have hhalf : (3*a+1)/2 ≠ 0 := by omega
  obtain ⟨v, b, hbOdd, hpart⟩ := Nat.exists_eq_two_pow_mul_odd hhalf
  have hbpar : b % 2 = 1 := by obtain ⟨z, hz⟩ := hbOdd; omega
  have hden : 3*a+1 = 2^(v+1)*b := by
    rw [Nat.pow_succ, show 2^v*2*b = 2*(2^v*b) by ac_rfl, ← hpart]
    omega
  have he : ∀ x, T (2*x) = x := by intro x; simp [T]
  have hstep : T a = (3*a+1)/2 := by simp [T, hpar]
  have hend : Nat.iterate T (v+1) a = b := by
    change Nat.iterate T v (T a) = b
    rw [hstep, hpart, even_run T he]
  by_cases doneEarly : b < n
  · exact ⟨v+1, hend ▸ doneEarly⟩
  have hprod : 0 < 3^k * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  have hr : 2^t*a + 1 = 3^k*m := by omega
  have hid : 2^(t+(v+1))*b + 3 = 3^(k+1)*m + 2^t := by
    calc
      _ = 2^t*(3*a+1) + 3 := by rw [Nat.pow_add, Nat.mul_assoc, ← hden]
      _ = 3*(2^t*a+1) + 2^t := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_add, Nat.mul_one]
        omega
      _ = _ := by rw [hr, Nat.pow_succ]; ac_rfl
  have hp : 2^(k+t+(v+1)) ≤ 3^(k+1) := by
    apply Nat.le_of_not_gt
    intro h
    have h' := scale_gap k (t+(v+1)) hk tail (by simpa only [Nat.add_assoc] using h)
    exact affine_bound (2^k) (2^(t+(v+1))) (3^(k+1)) (2^t) n m b hm
      (Nat.pow_le_pow_right (by decide) (by omega)) hnq hid (by omega) h'
  obtain ⟨j, hj⟩ := expanding n k t m a (v+1) b hn hk hnq hmOdd ha haOdd htk hna
    (by omega) hden hbpar (by omega) hp
  exact ⟨j+(v+1), by change Nat.iterate T (j+(v+1)) a < n; rw [append_run, hend]; exact hj⟩

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H2_R1_H3_R2_H2_R1
