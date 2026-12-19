import Target

private def adjP8 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun u v => if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0

private def adjP8Int : Fin 8 → Fin 8 → ℤ :=
  fun u v => if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0

private noncomputable def Xstep : Matrix (Fin 8) (Fin 8) ℂ :=
  (((1 / 2 : ℝ) : ℂ) * Complex.I) • adjP8

private noncomputable def Estep : Matrix (Fin 8) (Fin 8) ℂ :=
  NormedSpace.exp Xstep

private def revFin8 (u : Fin 8) : Fin 8 := ⟨7 - u.val, by omega⟩

private def Jmat : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun u v => if revFin8 u = v then 1 else 0

private lemma exp_nat_mul_Xstep (n : ℕ) :
    NormedSpace.exp (((((n : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) • adjP8) = Estep ^ n := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    have hEq : (((((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) • adjP8 =
        (((((k : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) • adjP8) + Xstep := by
      dsimp [Xstep]
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have hComm : Commute (((((k : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) • adjP8) Xstep := by
      dsimp [Xstep]
      exact (Commute.refl adjP8).smul_left _ |>.smul_right _
    rw [hEq, Matrix.exp_add_of_commute _ _ hComm, ih, pow_succ]
    rfl

private lemma adjP8_transpose : adjP8.transpose = adjP8 := by
  ext u v
  simp only [Matrix.transpose_apply, adjP8, Matrix.of_apply, or_comm]

private lemma adjP8_conjTranspose : adjP8.conjTranspose = adjP8 := by
  ext u v
  simp only [Matrix.conjTranspose_apply, adjP8, Matrix.of_apply, or_comm]
  split_ifs <;> simp

private lemma Estep_transpose : Estep.transpose = Estep := by
  dsimp [Estep]
  rw [← Matrix.exp_transpose]
  congr 1
  simp [Xstep, Matrix.transpose_smul, adjP8_transpose]

private lemma Estep_pow_transpose (n : ℕ) : (Estep ^ n).transpose = Estep ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, Estep_transpose, ← pow_succ', pow_succ]

private lemma Xstep_conjTranspose : Xstep.conjTranspose = -Xstep := by
  ext u v
  simp only [Matrix.conjTranspose_apply, Xstep, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have h := congrFun (congrFun adjP8_conjTranspose u) v
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  rw [h]
  ring

private lemma Estep_mul_conjTranspose : Estep * Estep.conjTranspose = 1 := by
  have hEct : Estep.conjTranspose = NormedSpace.exp (-Xstep) := by
    dsimp [Estep]
    rw [← Matrix.exp_conjTranspose, Xstep_conjTranspose]
  rw [hEct]
  dsimp [Estep]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl Xstep)),
    add_neg_cancel, NormedSpace.exp_zero]

private lemma Estep_conjTranspose_mul : Estep.conjTranspose * Estep = 1 := by
  have hEct : Estep.conjTranspose = NormedSpace.exp (-Xstep) := by
    dsimp [Estep]
    rw [← Matrix.exp_conjTranspose, Xstep_conjTranspose]
  rw [hEct]
  dsimp [Estep]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Xstep)),
    neg_add_cancel, NormedSpace.exp_zero]

private lemma Estep_pow_mul_conjTranspose (n : ℕ) :
    (Estep ^ n) * (Estep ^ n).conjTranspose = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Estep,
      Estep_mul_conjTranspose, Matrix.one_mul, ih]

private lemma Estep_pow_conjTranspose_mul (n : ℕ) :
    (Estep ^ n).conjTranspose * (Estep ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Estep.conjTranspose,
      Estep_conjTranspose_mul, Matrix.one_mul, ih]

private lemma Estep_pow_row_sum (n : ℕ) (u : Fin 8) :
    Finset.univ.sum (fun v : Fin 8 => Complex.normSq ((Estep ^ n) u v)) = 1 := by
  have h := congrFun (congrFun (Estep_pow_mul_conjTranspose n) u) u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma Estep_pow_entry_norm_le (n : ℕ) (u v : Fin 8) : ‖(Estep ^ n) u v‖ ≤ 1 := by
  have hsq : Complex.normSq ((Estep ^ n) u v) ≤ 1 := by
    rw [← Estep_pow_row_sum n u]
    exact Finset.single_le_sum (fun w _ => Complex.normSq_nonneg _) (Finset.mem_univ v)
  rw [Complex.norm_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hsq

private lemma Jmat_mul_Jmat : Jmat * Jmat = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (revFin8 u)]
  · simp only [↓reduceIte, one_mul]
    have hrr : revFin8 (revFin8 u) = u := by ext; dsimp [revFin8]; omega
    rw [hrr]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma Jmat_conj_adjP8 : Jmat * adjP8 * Jmat = adjP8 := by
  ext u v
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply]
  rw [Finset.sum_eq_single (revFin8 v)]
  · have hrr : revFin8 (revFin8 v) = v := by ext; dsimp [revFin8]; omega
    simp only [hrr, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (revFin8 u)]
    · simp only [↓reduceIte, one_mul, adjP8, Matrix.of_apply, revFin8]
      have hu := u.isLt; have hv := v.isLt
      by_cases h : u.val + 1 = v.val ∨ v.val + 1 = u.val
      · simp [h, show 7 - u.val + 1 = 7 - v.val ∨ 7 - v.val + 1 = 7 - u.val by omega]
      · simp [h, show ¬(7 - u.val + 1 = 7 - v.val ∨ 7 - v.val + 1 = 7 - u.val) by omega]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : revFin8 k ≠ v := by
      intro h; apply hk; have hrr : revFin8 (revFin8 k) = k := by ext; dsimp [revFin8]; omega
      rw [← h, hrr]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma Jmat_conj_Estep : Jmat * Estep * Jmat = Estep := by
  have hunit : IsUnit Jmat := ⟨⟨Jmat, Jmat, Jmat_mul_Jmat, Jmat_mul_Jmat⟩, rfl⟩
  have hinv : Jmat⁻¹ = Jmat := Matrix.inv_eq_right_inv Jmat_mul_Jmat
  have hX : Jmat * Xstep * Jmat⁻¹ = Xstep := by
    rw [hinv]
    simp only [Xstep, Matrix.mul_smul, Matrix.smul_mul, Jmat_conj_adjP8]
  have h := Matrix.exp_conj Jmat Xstep hunit
  rw [hX, hinv] at h
  exact h.symm

private lemma Estep_pow_centrosym (n : ℕ) (u v : Fin 8) :
    (Estep ^ n) (revFin8 u) (revFin8 v) = (Estep ^ n) u v := by
  have hconj : Jmat * (Estep ^ n) * Jmat = Estep ^ n := by
    induction n with
    | zero => simp [Jmat_mul_Jmat]
    | succ k ih =>
      calc Jmat * (Estep ^ (k + 1)) * Jmat
          = (Jmat * Estep ^ k * Jmat) * (Jmat * Estep * Jmat) := by
              rw [pow_succ]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Jmat Jmat, Jmat_mul_Jmat, Matrix.one_mul]
        _ = Estep ^ k * Estep := by rw [ih, Jmat_conj_Estep]
        _ = Estep ^ (k + 1) := by rw [pow_succ]
  have h := congrFun (congrFun hconj u) v
  simp only [Matrix.mul_apply, Jmat, Matrix.of_apply] at h
  rw [Finset.sum_eq_single (revFin8 v)] at h
  · have hrr : revFin8 (revFin8 v) = v := by ext; dsimp [revFin8]; omega
    simp only [hrr, ↓reduceIte, mul_one] at h
    rw [Finset.sum_eq_single (revFin8 u)] at h
    · simpa using h
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro k _ hk
    have hne : revFin8 k ≠ v := by
      intro heq; apply hk; have hrr : revFin8 (revFin8 k) = k := by ext; dsimp [revFin8]; omega
      rw [← heq, hrr]
    simp [hne]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private noncomputable def frobSq (M : Matrix (Fin 8) (Fin 8) ℂ) : ℝ :=
  Finset.univ.sum fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq (M u v)

private noncomputable def frob (M : Matrix (Fin 8) (Fin 8) ℂ) : ℝ :=
  Real.sqrt (frobSq M)

private lemma frobSq_nonneg (M : Matrix (Fin 8) (Fin 8) ℂ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma frob_nonneg (M : Matrix (Fin 8) (Fin 8) ℂ) : 0 ≤ frob M :=
  Real.sqrt_nonneg _

private lemma norm_entry_le_frob (M : Matrix (Fin 8) (Fin 8) ℂ) (u v : Fin 8) :
    ‖M u v‖ ≤ frob M := by
  dsimp [frob, frobSq]
  have h1 : Complex.normSq (M u v) ≤ Finset.univ.sum fun w : Fin 8 => Complex.normSq (M u w) :=
    Finset.single_le_sum (fun w _ => Complex.normSq_nonneg _) (Finset.mem_univ v)
  have h2 : (Finset.univ.sum fun w : Fin 8 => Complex.normSq (M u w)) ≤
      Finset.univ.sum fun u' : Fin 8 => Finset.univ.sum fun w : Fin 8 => Complex.normSq (M u' w) :=
    Finset.single_le_sum (fun u' _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ u)
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (h1.trans h2)

private lemma frob_le_of_sq_le {M : Matrix (Fin 8) (Fin 8) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : frobSq M ≤ r ^ 2) : frob M ≤ r := by
  dsimp [frob]
  rw [← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt h

private lemma frob_add_le (A B : Matrix (Fin 8) (Fin 8) ℂ) :
    frob (A + B) ≤ frob A + frob B := by
  apply frob_le_of_sq_le (add_nonneg (frob_nonneg A) (frob_nonneg B))
  have hCS : ∀ (f g : Fin 8 × Fin 8 → ℝ),
      (Finset.univ.sum fun p : Fin 8 × Fin 8 => f p * g p) ^ 2 ≤
      (Finset.univ.sum fun p : Fin 8 × Fin 8 => f p ^ 2) *
      (Finset.univ.sum fun p : Fin 8 × Fin 8 => g p ^ 2) :=
    fun f g => Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8 × Fin 8)) f g
  have hCS' := hCS (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  have hA : (Finset.univ.sum fun p : Fin 8 × Fin 8 => ‖A p.1 p.2‖ ^ 2) = frobSq A := by
    rw [Fintype.sum_prod_type]; simp [frobSq, Complex.normSq_eq_norm_sq]
  have hB : (Finset.univ.sum fun p : Fin 8 × Fin 8 => ‖B p.1 p.2‖ ^ 2) = frobSq B := by
    rw [Fintype.sum_prod_type]; simp [frobSq, Complex.normSq_eq_norm_sq]
  have hAB : Finset.univ.sum (fun p : Fin 8 × Fin 8 => ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ≤
      frob A * frob B := by
    rw [hA, hB] at hCS'
    have h1 := Real.sqrt_le_sqrt hCS'
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (frobSq_nonneg A)] at h1
    exact h1
  have hmain : frobSq (A + B) ≤ frobSq A + 2 * (Finset.univ.sum fun p : Fin 8 × Fin 8 => ‖A p.1 p.2‖ * ‖B p.1 p.2‖) + frobSq B := by
    rw [← hA, ← hB]
    have hsum : frobSq (A + B) = Finset.univ.sum fun p : Fin 8 × Fin 8 => ‖A p.1 p.2 + B p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; simp [frobSq, Complex.normSq_eq_norm_sq]
    rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have htri : ‖A p.1 p.2 + B p.1 p.2‖ ≤ ‖A p.1 p.2‖ + ‖B p.1 p.2‖ := norm_add_le _ _
    nlinarith [norm_nonneg (A p.1 p.2 + B p.1 p.2), norm_nonneg (A p.1 p.2), norm_nonneg (B p.1 p.2)]
  have hsqA : frob A ^ 2 = frobSq A := Real.sq_sqrt (frobSq_nonneg A)
  have hsqB : frob B ^ 2 = frobSq B := Real.sq_sqrt (frobSq_nonneg B)
  nlinarith

private lemma frob_neg (A : Matrix (Fin 8) (Fin 8) ℂ) : frob (-A) = frob A := by
  dsimp [frob, frobSq]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp

private lemma frob_mul_le (A B : Matrix (Fin 8) (Fin 8) ℂ) :
    frob (A * B) ≤ frob A * frob B := by
  apply frob_le_of_sq_le (mul_nonneg (frob_nonneg A) (frob_nonneg B))
  dsimp [frob]
  rw [mul_pow, Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
  dsimp [frobSq]
  have hrow : ∀ u v : Fin 8, Complex.normSq ((A * B) u v) ≤
      (Finset.univ.sum fun k : Fin 8 => Complex.normSq (A u k)) *
      (Finset.univ.sum fun k : Fin 8 => Complex.normSq (B k v)) := by
    intro u v
    rw [Complex.normSq_eq_norm_sq, Matrix.mul_apply]
    have htri : ‖Finset.univ.sum fun k : Fin 8 => A u k * B k v‖ ≤
        Finset.univ.sum fun k : Fin 8 => ‖A u k‖ * ‖B k v‖ := by
      calc ‖Finset.univ.sum fun k : Fin 8 => A u k * B k v‖
          ≤ Finset.univ.sum fun k : Fin 8 => ‖A u k * B k v‖ := norm_sum_le _ _
        _ = Finset.univ.sum fun k : Fin 8 => ‖A u k‖ * ‖B k v‖ := by
              refine Finset.sum_congr rfl fun k _ => norm_mul _ _
    have hsq : ‖Finset.univ.sum fun k : Fin 8 => A u k * B k v‖ ^ 2 ≤
        (Finset.univ.sum fun k : Fin 8 => ‖A u k‖ * ‖B k v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
      (fun k => ‖A u k‖) (fun k => ‖B k v‖)
    simpa [Complex.normSq_eq_norm_sq] using hsq.trans hcs
  calc Finset.univ.sum (fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq ((A * B) u v))
      ≤ Finset.univ.sum (fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 =>
          (Finset.univ.sum fun k : Fin 8 => Complex.normSq (A u k)) *
          (Finset.univ.sum fun k : Fin 8 => Complex.normSq (B k v))) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hrow u v
    _ = (Finset.univ.sum fun u : Fin 8 => Finset.univ.sum fun k : Fin 8 => Complex.normSq (A u k)) *
        (Finset.univ.sum fun v : Fin 8 => Finset.univ.sum fun k : Fin 8 => Complex.normSq (B k v)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (Finset.univ.sum fun u : Fin 8 => Finset.univ.sum fun k : Fin 8 => Complex.normSq (A u k)) *
        (Finset.univ.sum fun k : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq (B k v)) := by
        congr 1; exact Finset.sum_comm

private lemma frobSq_eq_trace_ct_mul (M : Matrix (Fin 8) (Fin 8) ℂ) :
    frobSq M = (Matrix.trace (M.conjTranspose * M)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, frobSq]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma frobSq_eq_trace_mul_ct (M : Matrix (Fin 8) (Fin 8) ℂ) :
    frobSq M = (Matrix.trace (M * M.conjTranspose)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, frobSq]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma frob_unitary_mul (U A : Matrix (Fin 8) (Fin 8) ℂ)
    (hU : U.conjTranspose * U = 1) : frob (U * A) = frob A := by
  dsimp [frob]
  congr 1
  rw [frobSq_eq_trace_ct_mul, frobSq_eq_trace_ct_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU, Matrix.one_mul]

private lemma frob_mul_unitary (A U : Matrix (Fin 8) (Fin 8) ℂ)
    (hU : U * U.conjTranspose = 1) : frob (A * U) = frob A := by
  dsimp [frob]
  congr 1
  rw [frobSq_eq_trace_mul_ct, frobSq_eq_trace_mul_ct, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]

private lemma frob_mul_approx {a b : ℕ} {Qa Qb Qc : Matrix (Fin 8) (Fin 8) ℂ} {ea eb δ : ℝ}
    (ha : frob (Estep ^ a - Qa) ≤ ea) (hb : frob (Estep ^ b - Qb) ≤ eb)
    (hc : frob (Qa * Qb - Qc) ≤ δ) :
    frob (Estep ^ (a + b) - Qc) ≤ ea + eb + ea * eb + δ := by
  have hsplit : Estep ^ (a + b) - Qc =
      (Estep ^ a * (Estep ^ b - Qb) + (Estep ^ a - Qa) * Estep ^ b +
        (-(Estep ^ a - Qa) * (Estep ^ b - Qb))) + (Qa * Qb - Qc) := by
    rw [pow_add]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul]
    abel
  rw [hsplit]
  have h1 := frob_add_le (Estep ^ a * (Estep ^ b - Qb) + (Estep ^ a - Qa) * Estep ^ b +
      (-(Estep ^ a - Qa) * (Estep ^ b - Qb))) (Qa * Qb - Qc)
  have h2 := frob_add_le (Estep ^ a * (Estep ^ b - Qb) + (Estep ^ a - Qa) * Estep ^ b)
      (-(Estep ^ a - Qa) * (Estep ^ b - Qb))
  have h3 := frob_add_le (Estep ^ a * (Estep ^ b - Qb)) ((Estep ^ a - Qa) * Estep ^ b)
  have hu1 : frob (Estep ^ a * (Estep ^ b - Qb)) = frob (Estep ^ b - Qb) :=
    frob_unitary_mul _ _ (Estep_pow_conjTranspose_mul a)
  have hu2 : frob ((Estep ^ a - Qa) * Estep ^ b) = frob (Estep ^ a - Qa) :=
    frob_mul_unitary _ _ (Estep_pow_mul_conjTranspose b)
  have hm : frob (-(Estep ^ a - Qa) * (Estep ^ b - Qb)) ≤
      frob (Estep ^ a - Qa) * frob (Estep ^ b - Qb) := by
    rw [Matrix.neg_mul, frob_neg]
    exact frob_mul_le _ _
  have hmul : frob (Estep ^ a - Qa) * frob (Estep ^ b - Qb) ≤ ea * eb :=
    mul_le_mul ha hb (frob_nonneg _) (le_trans (frob_nonneg _) ha)
  linarith

private lemma Xstep_pow_norm_le (k : ℕ) (u v : Fin 8) : ‖(Xstep ^ k) u v‖ ≤ 1 := by
  induction k generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc ‖Finset.univ.sum fun w : Fin 8 => Xstep u w * (Xstep ^ k) w v‖
        ≤ Finset.univ.sum fun w : Fin 8 => ‖Xstep u w * (Xstep ^ k) w v‖ := norm_sum_le _ _
      _ ≤ Finset.univ.sum fun w : Fin 8 => ‖Xstep u w‖ := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [norm_mul]
            calc ‖Xstep u w‖ * ‖(Xstep ^ k) w v‖ ≤ ‖Xstep u w‖ * 1 :=
                  mul_le_mul_of_nonneg_left (ih w v) (norm_nonneg _)
              _ = ‖Xstep u w‖ := mul_one _
      _ ≤ 1 := by
            have hterm : ∀ w : Fin 8, ‖Xstep u w‖ =
                if u.val + 1 = w.val ∨ w.val + 1 = u.val then (1 / 2 : ℝ) else 0 := by
              intro w
              simp only [Xstep, Matrix.smul_apply, adjP8, Matrix.of_apply, smul_eq_mul]
              split_ifs <;> simp
            simp_rw [hterm]
            fin_cases u <;> norm_num [Fin.sum_univ_eight]

private lemma factorial_inv_tail_bound :
    (∑' k : ℕ, (((k + 12).factorial : ℝ)⁻¹)) ≤ 1 / 200000000 := by
  have hle : ∀ k : ℕ, (((k + 12).factorial : ℝ)⁻¹) ≤ ((12 : ℕ).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hfac : (12 : ℕ).factorial * 2 ^ k ≤ (k + 12).factorial := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [show m + 1 + 12 = (m + 12) + 1 by omega, Nat.factorial_succ, pow_succ]
        calc (12 : ℕ).factorial * (2 ^ m * 2) = 2 * ((12 : ℕ).factorial * 2 ^ m) := by ring
          _ ≤ (m + 12 + 1) * (m + 12).factorial := Nat.mul_le_mul (by omega) ih
    have hpos1 : (0 : ℝ) < ((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k := by positivity
    have hcast : ((12 : ℕ).factorial : ℝ) * (2 : ℝ) ^ k ≤ ((k + 12).factorial : ℝ) := by
      exact_mod_cast hfac
    rw [one_div, inv_pow, ← mul_inv]
    exact inv_anti₀ hpos1 hcast
  have hsum_geom : Summable (fun k : ℕ => ((12 : ℕ).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_fac : Summable (fun k : ℕ => (((k + 12).factorial : ℝ)⁻¹)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum_geom
  have htsum : (∑' k : ℕ, (((k + 12).factorial : ℝ)⁻¹)) ≤
      ∑' k : ℕ, ((12 : ℕ).factorial : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ k) :=
    Summable.tsum_le_tsum hle hsum_fac hsum_geom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum
  norm_num [Nat.factorial] at htsum ⊢
  linarith

private lemma Estep_sub_taylor11 (u v : Fin 8) :
    ‖Estep u v - (Finset.range 12).sum (fun k => ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v)‖ ≤
      1 / 200000000 := by
  have hexp : Estep = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (Xstep ^ k) := by
    dsimp [Estep]
    rw [NormedSpace.exp_eq_tsum ℂ]
  have hsumm_entry : ∀ u' v' : Fin 8, Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u' v') := by
    intro u' v'
    refine Summable.of_norm_bounded (g := fun k : ℕ => ((k.factorial : ℝ)⁻¹)) ?_ ?_
    · simpa using (Real.summable_pow_div_factorial 1)
    · intro k
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc ((k.factorial : ℝ)⁻¹) * ‖(Xstep ^ k) u' v'‖ ≤ ((k.factorial : ℝ)⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left (Xstep_pow_norm_le k u' v') (by positivity)
        _ = (k.factorial : ℝ)⁻¹ := mul_one _
  have hsumm_u : ∀ u' : Fin 8, Summable (fun k : ℕ => (fun v' : Fin 8 => (((k.factorial : ℂ)⁻¹) • (Xstep ^ k)) u' v')) := by
    intro u'
    rw [Pi.summable]
    intro v'
    simpa [Matrix.smul_apply, smul_eq_mul] using hsumm_entry u' v'
  have hsumm_mat : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (Xstep ^ k)) := by
    change Summable (fun k : ℕ => fun u' v' : Fin 8 => (((k.factorial : ℂ)⁻¹) • (Xstep ^ k)) u' v')
    rw [Pi.summable]
    exact hsumm_u
  have happly : Estep u v = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v := by
    rw [hexp]
    let ev : Matrix (Fin 8) (Fin 8) ℂ →+ ℂ :=
      { toFun := fun M => M u v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hcont : Continuous ev := (continuous_apply v).comp (continuous_apply u)
    have hmap : (∑' k : ℕ, (((k.factorial : ℂ)⁻¹) • (Xstep ^ k)) u v) = (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (Xstep ^ k)) u v :=
      (hsumm_mat.hasSum.map ev hcont).tsum_eq
    exact hmap.symm.trans (tsum_congr fun k => by simp [Matrix.smul_apply, smul_eq_mul])
  rw [happly, ← (hsumm_entry u v).sum_add_tsum_nat_add 12, add_sub_cancel_left]
  have htail_summ : Summable (fun k : ℕ => ((k + 12).factorial : ℝ)⁻¹) := by
    have := (Real.summable_pow_div_factorial 1).comp_injective (add_left_injective 12)
    simpa [Function.comp_def, add_comm] using this
  calc ‖∑' k : ℕ, (((k + 12).factorial : ℂ)⁻¹) * (Xstep ^ (k + 12)) u v‖
      ≤ ∑' k : ℕ, ‖(((k + 12).factorial : ℂ)⁻¹) * (Xstep ^ (k + 12)) u v‖ :=
        norm_tsum_le_tsum_norm (by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) htail_summ
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          calc (((k + 12).factorial : ℝ)⁻¹) * ‖(Xstep ^ (k + 12)) u v‖
              ≤ (((k + 12).factorial : ℝ)⁻¹) * 1 :=
                mul_le_mul_of_nonneg_left (Xstep_pow_norm_le _ _ _) (by positivity)
            _ = ((k + 12).factorial : ℝ)⁻¹ := mul_one _)
    _ ≤ ∑' k : ℕ, ((k + 12).factorial : ℝ)⁻¹ := by
          refine Summable.tsum_le_tsum (fun k => ?_) ?_ htail_summ
          · rw [norm_mul, norm_inv, Complex.norm_natCast]
            calc (((k + 12).factorial : ℝ)⁻¹) * ‖(Xstep ^ (k + 12)) u v‖
                ≤ (((k + 12).factorial : ℝ)⁻¹) * 1 :=
                  mul_le_mul_of_nonneg_left (Xstep_pow_norm_le _ _ _) (by positivity)
              _ = ((k + 12).factorial : ℝ)⁻¹ := mul_one _
          · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) htail_summ
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            calc (((k + 12).factorial : ℝ)⁻¹) * ‖(Xstep ^ (k + 12)) u v‖
                ≤ (((k + 12).factorial : ℝ)⁻¹) * 1 :=
                  mul_le_mul_of_nonneg_left (Xstep_pow_norm_le _ _ _) (by positivity)
              _ = ((k + 12).factorial : ℝ)⁻¹ := mul_one _
    _ ≤ 1 / 200000000 := factorial_inv_tail_bound

private def Sscale : ℤ := 100000000
private def Dscale : ℤ := 81749606400

private noncomputable def matOfInt (M : Fin 8 → Fin 8 → ℤ × ℤ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun u v =>
    Complex.ofReal (((M u v).1 : ℝ) / (Sscale : ℝ)) +
    Complex.ofReal (((M u v).2 : ℝ) / (Sscale : ℝ)) * Complex.I

private def mulIntMat (A B : Fin 8 → Fin 8 → ℤ) : Fin 8 → Fin 8 → ℤ :=
  fun u v => (List.finRange 8).foldl (fun acc k => acc + A u k * B k v) 0

private def powIntMat : ℕ → Fin 8 → Fin 8 → ℤ
  | 0 => fun u v => if u = v then 1 else 0
  | k + 1 => mulIntMat (powIntMat k) adjP8Int

private def taylorCoeff (k : ℕ) : ℤ := Dscale / ((k.factorial : ℤ) * (2 : ℤ) ^ k)

private def T11Int (u v : Fin 8) : ℤ × ℤ :=
  (List.range 12).foldl (fun (acc : ℤ × ℤ) k =>
    let c := taylorCoeff k * powIntMat k u v
    match k % 4 with
    | 0 => (acc.1 + c, acc.2)
    | 1 => (acc.1, acc.2 + c)
    | 2 => (acc.1 - c, acc.2)
    | _ => (acc.1, acc.2 - c)) (0, 0)

private def cmatMulInt (A B : Fin 8 → Fin 8 → ℤ × ℤ) : Fin 8 → Fin 8 → ℤ × ℤ :=
  fun u v => (List.finRange 8).foldl (fun (acc : ℤ × ℤ) k =>
    let a := A u k; let b := B k v
    (acc.1 + a.1 * b.1 - a.2 * b.2, acc.2 + a.1 * b.2 + a.2 * b.1)) (0, 0)

private def checkMulEntry (A B C : Fin 8 → Fin 8 → ℤ × ℤ) : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun v =>
      let p := cmatMulInt A B u v
      let dr := p.1 - Sscale * (C u v).1
      let di := p.2 - Sscale * (C u v).2
      decide (|dr| ≤ 50000000 ∧ |di| ≤ 50000000)

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (acc : ℤ) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, add_assoc]

private lemma foldl_pair_eq_sum {α : Type*} (l : List α) (f g : α → ℤ) (a b : ℤ) :
    l.foldl (fun (p : ℤ × ℤ) x => (p.1 + f x, p.2 + g x)) (a, b) =
      (a + (l.map f).sum, b + (l.map g).sum) := by
  induction l generalizing a b with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, add_assoc]

private lemma frob_of_checkMulEntry {A B C : Fin 8 → Fin 8 → ℤ × ℤ}
    (h : checkMulEntry A B C = true) :
    frob (matOfInt A * matOfInt B - matOfInt C) ≤ (1 : ℝ) / 10000000 := by
  have hP : ∀ u v : Fin 8, (matOfInt A * matOfInt B) u v =
      Complex.ofReal (((cmatMulInt A B u v).1 : ℝ) / ((Sscale : ℝ) ^ 2)) +
      Complex.ofReal (((cmatMulInt A B u v).2 : ℝ) / ((Sscale : ℝ) ^ 2)) * Complex.I := by
    intro u v
    simp only [Matrix.mul_apply, matOfInt, Matrix.of_apply, cmatMulInt]
    have hfold : (List.finRange 8).foldl (fun (acc : ℤ × ℤ) k =>
        let a := A u k; let b := B k v
        (acc.1 + a.1 * b.1 - a.2 * b.2, acc.2 + a.1 * b.2 + a.2 * b.1)) (0, 0) =
        ((List.finRange 8).foldl (fun (acc : ℤ × ℤ) k =>
          (acc.1 + ((A u k).1 * (B k v).1 - (A u k).2 * (B k v).2),
           acc.2 + ((A u k).1 * (B k v).2 + (A u k).2 * (B k v).1))) (0, 0)) := by
      congr 1; funext acc k; exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    rw [hfold, foldl_pair_eq_sum]
    simp only [zero_add, ← Fin.sum_univ_def, Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_mul]
    rw [Finset.sum_div, Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    have hS : (Sscale : ℂ) ≠ 0 := by norm_num [Sscale]
    field_simp [hS]
    ring_nf
    simp [Complex.I_sq]
    ring
  apply frob_le_of_sq_le (by positivity)
  dsimp [frobSq]
  have hentry : ∀ u v : Fin 8, Complex.normSq ((matOfInt A * matOfInt B - matOfInt C) u v) ≤
      ((1 : ℝ) / 10000000) ^ 2 / 64 := by
    intro u v
    dsimp [checkMulEntry] at h
    rw [List.all_eq_true] at h
    have hu := h u (List.mem_finRange u)
    rw [List.all_eq_true] at hu
    have hv := hu v (List.mem_finRange v)
    rw [decide_eq_true_eq] at hv
    have hdr : |((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)| ≤ 50000000 := by
      have h1 : (|(cmatMulInt A B u v).1 - Sscale * (C u v).1| : ℝ) ≤ 50000000 := by exact_mod_cast hv.1
      simpa using h1
    have hdi : |((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)| ≤ 50000000 := by
      have h1 : (|(cmatMulInt A B u v).2 - Sscale * (C u v).2| : ℝ) ≤ 50000000 := by exact_mod_cast hv.2
      simpa using h1
    rw [Matrix.sub_apply, hP u v]
    dsimp only [matOfInt, Matrix.of_apply]
    have hS : (Sscale : ℝ) ≠ 0 := by norm_num [Sscale]
    have hre : ((Complex.ofReal (((cmatMulInt A B u v).1 : ℝ) / (Sscale : ℝ) ^ 2) +
        Complex.ofReal (((cmatMulInt A B u v).2 : ℝ) / (Sscale : ℝ) ^ 2) * Complex.I) -
        (Complex.ofReal (((C u v).1 : ℝ) / (Sscale : ℝ)) +
        Complex.ofReal (((C u v).2 : ℝ) / (Sscale : ℝ)) * Complex.I)).re =
        (((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)) / ((Sscale : ℝ) ^ 2) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      field_simp [hS]
    have him : ((Complex.ofReal (((cmatMulInt A B u v).1 : ℝ) / (Sscale : ℝ) ^ 2) +
        Complex.ofReal (((cmatMulInt A B u v).2 : ℝ) / (Sscale : ℝ) ^ 2) * Complex.I) -
        (Complex.ofReal (((C u v).1 : ℝ) / (Sscale : ℝ)) +
        Complex.ofReal (((C u v).2 : ℝ) / (Sscale : ℝ)) * Complex.I)).im =
        (((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)) / ((Sscale : ℝ) ^ 2) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
      field_simp [hS]
    rw [Complex.normSq_apply, hre, him]
    have hdr2 : (((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)) ^ 2 ≤ 50000000 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdr 2
    have hdi2 : (((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)) ^ 2 ≤ 50000000 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdi 2
    have hS4 : (0 : ℝ) < ((Sscale : ℝ) ^ 2) ^ 2 := by norm_num [Sscale]
    have hsum_sq : ((((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)) / (Sscale : ℝ) ^ 2) *
        ((((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)) / (Sscale : ℝ) ^ 2) +
        ((((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)) / (Sscale : ℝ) ^ 2) *
        ((((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)) / (Sscale : ℝ) ^ 2) =
        ((((cmatMulInt A B u v).1 : ℝ) - (Sscale : ℝ) * ((C u v).1 : ℝ)) ^ 2 +
         (((cmatMulInt A B u v).2 : ℝ) - (Sscale : ℝ) * ((C u v).2 : ℝ)) ^ 2) / (((Sscale : ℝ) ^ 2) ^ 2) := by ring
    rw [hsum_sq, div_le_iff₀ hS4]
    norm_num [Sscale] at hdr2 hdi2 ⊢
    linarith
  calc Finset.univ.sum (fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq ((matOfInt A * matOfInt B - matOfInt C) u v))
      ≤ Finset.univ.sum (fun _ : Fin 8 => Finset.univ.sum fun _ : Fin 8 => ((1 : ℝ) / 10000000) ^ 2 / 64) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry u v
    _ = ((1 : ℝ) / 10000000) ^ 2 := by norm_num

private def Q_1 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (88010117, 0)
  | 0, 1 => (0, 45961394)
  | 0, 2 => (-11738012, 0)
  | 0, 3 => (0, -1981311)
  | 0, 4 => (249758, 0)
  | 0, 5 => (0, 25126)
  | 0, 6 => (-2103, 0)
  | 0, 7 => (0, -151)
  | 1, 0 => (0, 45961394)
  | 1, 1 => (76272105, 0)
  | 1, 2 => (0, 43980083)
  | 1, 3 => (-11488255, 0)
  | 1, 4 => (0, -1956185)
  | 1, 5 => (247654, 0)
  | 1, 6 => (0, 24975)
  | 1, 7 => (-2103, 0)
  | 2, 0 => (-11738012, 0)
  | 2, 1 => (0, 43980083)
  | 2, 2 => (76521862, 0)
  | 2, 3 => (0, 44005209)
  | 2, 4 => (-11490358, 0)
  | 2, 5 => (0, -1956336)
  | 2, 6 => (247654, 0)
  | 2, 7 => (0, 25126)
  | 3, 0 => (0, -1981311)
  | 3, 1 => (-11488255, 0)
  | 3, 2 => (0, 44005209)
  | 3, 3 => (76519759, 0)
  | 3, 4 => (0, 44005058)
  | 3, 5 => (-11490358, 0)
  | 3, 6 => (0, -1956185)
  | 3, 7 => (249758, 0)
  | 4, 0 => (249758, 0)
  | 4, 1 => (0, -1956185)
  | 4, 2 => (-11490358, 0)
  | 4, 3 => (0, 44005058)
  | 4, 4 => (76519759, 0)
  | 4, 5 => (0, 44005209)
  | 4, 6 => (-11488255, 0)
  | 4, 7 => (0, -1981311)
  | 5, 0 => (0, 25126)
  | 5, 1 => (247654, 0)
  | 5, 2 => (0, -1956336)
  | 5, 3 => (-11490358, 0)
  | 5, 4 => (0, 44005209)
  | 5, 5 => (76521862, 0)
  | 5, 6 => (0, 43980083)
  | 5, 7 => (-11738012, 0)
  | 6, 0 => (-2103, 0)
  | 6, 1 => (0, 24975)
  | 6, 2 => (247654, 0)
  | 6, 3 => (0, -1956185)
  | 6, 4 => (-11488255, 0)
  | 6, 5 => (0, 43980083)
  | 6, 6 => (76272105, 0)
  | 6, 7 => (0, 45961394)
  | 7, 0 => (0, -151)
  | 7, 1 => (-2103, 0)
  | 7, 2 => (0, 25126)
  | 7, 3 => (249758, 0)
  | 7, 4 => (0, -1981311)
  | 7, 5 => (-11738012, 0)
  | 7, 6 => (0, 45961394)
  | _, _ => (88010117, 0)

private def Q_2 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (57672480, 0)
  | 0, 1 => (0, 70566806)
  | 0, 2 => (-38682974, 0)
  | 0, 3 => (0, -13598288)
  | 0, 4 => (3519815, 0)
  | 0, 5 => (0, 721460)
  | 0, 6 => (-122435, 0)
  | 0, 7 => (0, -17994)
  | 1, 0 => (0, 70566806)
  | 1, 1 => (18989506, 0)
  | 1, 2 => (0, 56968518)
  | 1, 3 => (-35163161, 0)
  | 1, 4 => (0, -12876828)
  | 1, 5 => (3397378, 0)
  | 1, 6 => (0, 703465)
  | 1, 7 => (-122435, 0)
  | 2, 0 => (-38682974, 0)
  | 2, 1 => (0, 56968518)
  | 2, 2 => (22509319, 0)
  | 2, 3 => (0, 57689977)
  | 2, 4 => (-35285596, 0)
  | 2, 5 => (0, -12894823)
  | 2, 6 => (3397378, 0)
  | 2, 7 => (0, 721460)
  | 3, 0 => (0, -13598288)
  | 3, 1 => (-35163161, 0)
  | 3, 2 => (0, 57689977)
  | 3, 3 => (22386884, 0)
  | 3, 4 => (0, 57671983)
  | 3, 5 => (-35285596, 0)
  | 3, 6 => (0, -12876828)
  | 3, 7 => (3519815, 0)
  | 4, 0 => (3519815, 0)
  | 4, 1 => (0, -12876828)
  | 4, 2 => (-35285596, 0)
  | 4, 3 => (0, 57671983)
  | 4, 4 => (22386884, 0)
  | 4, 5 => (0, 57689977)
  | 4, 6 => (-35163161, 0)
  | 4, 7 => (0, -13598288)
  | 5, 0 => (0, 721460)
  | 5, 1 => (3397378, 0)
  | 5, 2 => (0, -12894823)
  | 5, 3 => (-35285596, 0)
  | 5, 4 => (0, 57689977)
  | 5, 5 => (22509319, 0)
  | 5, 6 => (0, 56968518)
  | 5, 7 => (-38682974, 0)
  | 6, 0 => (-122435, 0)
  | 6, 1 => (0, 703465)
  | 6, 2 => (3397378, 0)
  | 6, 3 => (0, -12876828)
  | 6, 4 => (-35163161, 0)
  | 6, 5 => (0, 56968518)
  | 6, 6 => (18989506, 0)
  | 6, 7 => (0, 70566806)
  | 7, 0 => (0, -17994)
  | 7, 1 => (-122435, 0)
  | 7, 2 => (0, 721460)
  | 7, 3 => (3519815, 0)
  | 7, 4 => (0, -13598288)
  | 7, 5 => (-38682974, 0)
  | 7, 6 => (0, 70566806)
  | _, _ => (57672480, 0)

private def Q_3 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (22603929, 0)
  | 0, 1 => (0, 64812168)
  | 0, 2 => (-61812543, 0)
  | 0, 3 => (0, -35209118)
  | 0, 4 => (14342789, 0)
  | 0, 5 => (0, 4557755)
  | 0, 6 => (-1187422, 0)
  | 0, 7 => (0, -271786)
  | 1, 0 => (0, 64812168)
  | 1, 1 => (-39208614, 0)
  | 1, 2 => (0, 29603050)
  | 1, 3 => (-47469756, 0)
  | 1, 4 => (0, -30651364)
  | 1, 5 => (13155365, 0)
  | 1, 6 => (0, 4285967)
  | 1, 7 => (-1187422, 0)
  | 2, 0 => (-61812543, 0)
  | 2, 1 => (0, 29603049)
  | 2, 2 => (-24865827, 0)
  | 2, 3 => (0, 34160803)
  | 2, 4 => (-48657178, 0)
  | 2, 5 => (0, -30923152)
  | 2, 6 => (13155365, 0)
  | 2, 7 => (0, 4557755)
  | 3, 0 => (0, -35209118)
  | 3, 1 => (-47469756, 0)
  | 3, 2 => (0, 34160803)
  | 3, 3 => (-26053248, 0)
  | 3, 4 => (0, 33889017)
  | 3, 5 => (-48657178, 0)
  | 3, 6 => (0, -30651364)
  | 3, 7 => (14342789, 0)
  | 4, 0 => (14342789, 0)
  | 4, 1 => (0, -30651364)
  | 4, 2 => (-48657178, 0)
  | 4, 3 => (0, 33889017)
  | 4, 4 => (-26053248, 0)
  | 4, 5 => (0, 34160803)
  | 4, 6 => (-47469756, 0)
  | 4, 7 => (0, -35209118)
  | 5, 0 => (0, 4557755)
  | 5, 1 => (13155365, 0)
  | 5, 2 => (0, -30923152)
  | 5, 3 => (-48657178, 0)
  | 5, 4 => (0, 34160803)
  | 5, 5 => (-24865827, 0)
  | 5, 6 => (0, 29603049)
  | 5, 7 => (-61812543, 0)
  | 6, 0 => (-1187422, 0)
  | 6, 1 => (0, 4285967)
  | 6, 2 => (13155365, 0)
  | 6, 3 => (0, -30651364)
  | 6, 4 => (-47469756, 0)
  | 6, 5 => (0, 29603050)
  | 6, 6 => (-39208614, 0)
  | 6, 7 => (0, 64812168)
  | 7, 0 => (0, -271786)
  | 7, 1 => (-1187422, 0)
  | 7, 2 => (0, 4557755)
  | 7, 3 => (14342789, 0)
  | 7, 4 => (0, -35209118)
  | 7, 5 => (-61812543, 0)
  | 7, 6 => (0, 64812168)
  | _, _ => (22603929, 0)

private def Q_4 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-3302169, 0)
  | 0, 1 => (0, 36412817)
  | 0, 2 => (-64525705, 0)
  | 0, 3 => (0, -56225913)
  | 0, 4 => (33021023, 0)
  | 0, 5 => (0, 14730030)
  | 0, 6 => (-5291494, 0)
  | 0, 7 => (0, -1708986)
  | 1, 0 => (0, 36412817)
  | 1, 1 => (-67827873, 0)
  | 1, 2 => (0, -19813097)
  | 1, 3 => (-31504683, 0)
  | 1, 4 => (0, -41495884)
  | 1, 5 => (27729528, 0)
  | 1, 6 => (0, 13021043)
  | 1, 7 => (-5291494, 0)
  | 2, 0 => (-64525705, 0)
  | 2, 1 => (0, -19813097)
  | 2, 2 => (-34806851, 0)
  | 2, 3 => (0, -5083069)
  | 2, 4 => (-36796176, 0)
  | 2, 5 => (0, -43204871)
  | 2, 6 => (27729528, 0)
  | 2, 7 => (0, 14730030)
  | 3, 0 => (0, -56225913)
  | 3, 1 => (-31504683, 0)
  | 3, 2 => (0, -5083069)
  | 3, 3 => (-40098344, 0)
  | 3, 4 => (0, -6792054)
  | 3, 5 => (-36796176, 0)
  | 3, 6 => (0, -41495884)
  | 3, 7 => (33021023, 0)
  | 4, 0 => (33021023, 0)
  | 4, 1 => (0, -41495884)
  | 4, 2 => (-36796176, 0)
  | 4, 3 => (0, -6792054)
  | 4, 4 => (-40098344, 0)
  | 4, 5 => (0, -5083069)
  | 4, 6 => (-31504683, 0)
  | 4, 7 => (0, -56225913)
  | 5, 0 => (0, 14730030)
  | 5, 1 => (27729528, 0)
  | 5, 2 => (0, -43204871)
  | 5, 3 => (-36796176, 0)
  | 5, 4 => (0, -5083069)
  | 5, 5 => (-34806851, 0)
  | 5, 6 => (0, -19813097)
  | 5, 7 => (-64525705, 0)
  | 6, 0 => (-5291494, 0)
  | 6, 1 => (0, 13021043)
  | 6, 2 => (27729528, 0)
  | 6, 3 => (0, -41495884)
  | 6, 4 => (-31504683, 0)
  | 6, 5 => (0, -19813097)
  | 6, 6 => (-67827873, 0)
  | 6, 7 => (0, 36412817)
  | 7, 0 => (0, -1708986)
  | 7, 1 => (-5291494, 0)
  | 7, 2 => (0, 14730030)
  | 7, 3 => (33021023, 0)
  | 7, 4 => (0, -56225913)
  | 7, 5 => (-64525705, 0)
  | 7, 6 => (0, 36412817)
  | _, _ => (-3302169, 0)

private def Q_5 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-13103176, 0)
  | 0, 1 => (0, 3725259)
  | 0, 2 => (-43779459, 0)
  | 0, 3 => (0, -62598745)
  | 0, 4 => (52220202, 0)
  | 0, 5 => (0, 31488307)
  | 0, 6 => (-14790987, 0)
  | 0, 7 => (0, -6476789)
  | 1, 0 => (0, 3725258)
  | 1, 1 => (-56882634, 0)
  | 1, 2 => (0, -58873487)
  | 1, 3 => (8440743, 0)
  | 1, 4 => (0, -31110438)
  | 1, 5 => (37429215, 0)
  | 1, 6 => (0, 25011518)
  | 1, 7 => (-14790987, 0)
  | 2, 0 => (-43779459, 0)
  | 2, 1 => (0, -58873488)
  | 2, 2 => (-4662432, 0)
  | 2, 3 => (0, -27385182)
  | 2, 4 => (-6350243, 0)
  | 2, 5 => (0, -37587228)
  | 2, 6 => (37429215, 0)
  | 2, 7 => (0, 31488307)
  | 3, 0 => (0, -62598745)
  | 3, 1 => (8440743, 0)
  | 3, 2 => (0, -27385181)
  | 3, 3 => (-19453417, 0)
  | 3, 4 => (0, -33861969)
  | 3, 5 => (-6350242, 0)
  | 3, 6 => (0, -31110439)
  | 3, 7 => (52220201, 0)
  | 4, 0 => (52220201, 0)
  | 4, 1 => (0, -31110439)
  | 4, 2 => (-6350242, 0)
  | 4, 3 => (0, -33861969)
  | 4, 4 => (-19453417, 0)
  | 4, 5 => (0, -27385181)
  | 4, 6 => (8440743, 0)
  | 4, 7 => (0, -62598745)
  | 5, 0 => (0, 31488307)
  | 5, 1 => (37429215, 0)
  | 5, 2 => (0, -37587228)
  | 5, 3 => (-6350243, 0)
  | 5, 4 => (0, -27385182)
  | 5, 5 => (-4662432, 0)
  | 5, 6 => (0, -58873488)
  | 5, 7 => (-43779459, 0)
  | 6, 0 => (-14790987, 0)
  | 6, 1 => (0, 25011518)
  | 6, 2 => (37429215, 0)
  | 6, 3 => (0, -31110438)
  | 6, 4 => (8440743, 0)
  | 6, 5 => (0, -58873487)
  | 6, 6 => (-56882634, 0)
  | 6, 7 => (0, 3725258)
  | 7, 0 => (0, -6476789)
  | 7, 1 => (-14790987, 0)
  | 7, 2 => (0, 31488307)
  | 7, 3 => (52220202, 0)
  | 7, 4 => (0, -62598745)
  | 7, 5 => (-43779459, 0)
  | 7, 6 => (0, 3725259)
  | _, _ => (-13103176, 0)

private def Q_6 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-9222926, 0)
  | 0, 1 => (0, -16190907)
  | 0, 2 => (-11473741, 0)
  | 0, 3 => (0, -47699430)
  | 0, 4 => (60290355, 0)
  | 0, 5 => (0, 49385432)
  | 0, 6 => (-29485972, 0)
  | 0, 7 => (0, -17396524)
  | 1, 0 => (0, -16190908)
  | 1, 1 => (-20696666, 0)
  | 1, 2 => (0, -63890337)
  | 1, 3 => (48816615, 0)
  | 1, 4 => (0, 1686002)
  | 1, 5 => (30804384, 0)
  | 1, 6 => (0, 31988910)
  | 1, 7 => (-29485972, 0)
  | 2, 0 => (-11473741, 0)
  | 2, 1 => (0, -63890338)
  | 2, 2 => (39593690, 0)
  | 2, 3 => (0, -14504905)
  | 2, 4 => (19330643, 0)
  | 2, 5 => (0, -15710520)
  | 2, 6 => (30804384, 0)
  | 2, 7 => (0, 49385432)
  | 3, 0 => (0, -47699430)
  | 3, 1 => (48816615, 0)
  | 3, 2 => (0, -14504905)
  | 3, 3 => (10107720, 0)
  | 3, 4 => (0, -31901427)
  | 3, 5 => (19330644, 0)
  | 3, 6 => (0, 1686001)
  | 3, 7 => (60290355, 0)
  | 4, 0 => (60290355, 0)
  | 4, 1 => (0, 1686001)
  | 4, 2 => (19330644, 0)
  | 4, 3 => (0, -31901427)
  | 4, 4 => (10107720, 0)
  | 4, 5 => (0, -14504905)
  | 4, 6 => (48816615, 0)
  | 4, 7 => (0, -47699430)
  | 5, 0 => (0, 49385432)
  | 5, 1 => (30804384, 0)
  | 5, 2 => (0, -15710520)
  | 5, 3 => (19330643, 0)
  | 5, 4 => (0, -14504905)
  | 5, 5 => (39593690, 0)
  | 5, 6 => (0, -63890338)
  | 5, 7 => (-11473741, 0)
  | 6, 0 => (-29485972, 0)
  | 6, 1 => (0, 31988910)
  | 6, 2 => (30804384, 0)
  | 6, 3 => (0, 1686002)
  | 6, 4 => (48816615, 0)
  | 6, 5 => (0, -63890337)
  | 6, 6 => (-20696666, 0)
  | 6, 7 => (0, -16190908)
  | 7, 0 => (0, -17396524)
  | 7, 1 => (-29485972, 0)
  | 7, 2 => (0, 49385432)
  | 7, 3 => (60290355, 0)
  | 7, 4 => (0, -47699430)
  | 7, 5 => (-11473741, 0)
  | 7, 6 => (0, -16190907)
  | _, _ => (-9222926, 0)

private def Q_7 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-135060, 0)
  | 0, 1 => (0, -17218544)
  | 0, 2 => (14383591, 0)
  | 0, 3 => (0, -18116151)
  | 0, 4 => (49413393, 0)
  | 0, 5 => (0, 59058484)
  | 0, 6 => (-44097217, 0)
  | 0, 7 => (0, -35975934)
  | 1, 0 => (0, -17218545)
  | 1, 1 => (14248531, 0)
  | 1, 2 => (0, -35334694)
  | 1, 3 => (63796985, 0)
  | 1, 4 => (0, 40942335)
  | 1, 5 => (5316176, 0)
  | 1, 6 => (0, 23082554)
  | 1, 7 => (-44097217, 0)
  | 2, 0 => (14383592, 0)
  | 2, 1 => (0, -35334694)
  | 2, 2 => (63661923, 0)
  | 2, 3 => (0, 23723792)
  | 2, 4 => (19699767, 0)
  | 2, 5 => (0, 4966404)
  | 2, 6 => (5316176, 0)
  | 2, 7 => (0, 59058486)
  | 3, 0 => (0, -18116151)
  | 3, 1 => (63796985, 0)
  | 3, 2 => (0, 23723792)
  | 3, 3 => (19564709, 0)
  | 3, 4 => (0, -12252140)
  | 3, 5 => (19699768, 0)
  | 3, 6 => (0, 40942334)
  | 3, 7 => (49413393, 0)
  | 4, 0 => (49413393, 0)
  | 4, 1 => (0, 40942334)
  | 4, 2 => (19699768, 0)
  | 4, 3 => (0, -12252140)
  | 4, 4 => (19564709, 0)
  | 4, 5 => (0, 23723792)
  | 4, 6 => (63796985, 0)
  | 4, 7 => (0, -18116151)
  | 5, 0 => (0, 59058486)
  | 5, 1 => (5316176, 0)
  | 5, 2 => (0, 4966404)
  | 5, 3 => (19699767, 0)
  | 5, 4 => (0, 23723792)
  | 5, 5 => (63661923, 0)
  | 5, 6 => (0, -35334694)
  | 5, 7 => (14383592, 0)
  | 6, 0 => (-44097217, 0)
  | 6, 1 => (0, 23082554)
  | 6, 2 => (5316176, 0)
  | 6, 3 => (0, 40942335)
  | 6, 4 => (63796985, 0)
  | 6, 5 => (0, -35334694)
  | 6, 6 => (14248531, 0)
  | 6, 7 => (0, -17218545)
  | 7, 0 => (0, -35975934)
  | 7, 1 => (-44097217, 0)
  | 7, 2 => (0, 59058484)
  | 7, 3 => (49413393, 0)
  | 7, 4 => (0, -18116151)
  | 7, 5 => (14383591, 0)
  | 7, 6 => (0, -17218544)
  | _, _ => (-135060, 0)

private def Q_8 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (5857178, 0)
  | 0, 1 => (0, -5618490)
  | 0, 2 => (21944663, 0)
  | 0, 3 => (0, 10179012)
  | 0, 4 => (22157538, 0)
  | 0, 5 => (0, 53523528)
  | 0, 6 => (-49064003, 0)
  | 0, 7 => (0, -59882752)
  | 1, 0 => (0, -5618490)
  | 1, 1 => (27801840, 0)
  | 1, 2 => (0, 4560522)
  | 1, 3 => (44102201, 0)
  | 1, 4 => (0, 63702541)
  | 1, 5 => (-26906467, 0)
  | 1, 6 => (0, -6359220)
  | 1, 7 => (-49064003, 0)
  | 2, 0 => (21944663, 0)
  | 2, 1 => (0, 4560522)
  | 2, 2 => (49959377, 0)
  | 2, 3 => (0, 58084053)
  | 2, 4 => (-4961804, 0)
  | 2, 5 => (0, 3819792)
  | 2, 6 => (-26906467, 0)
  | 2, 7 => (0, 53523528)
  | 3, 0 => (0, 10179012)
  | 3, 1 => (44102201, 0)
  | 3, 2 => (0, 58084053)
  | 3, 3 => (895375, 0)
  | 3, 4 => (0, -1798698)
  | 3, 5 => (-4961804, 0)
  | 3, 6 => (0, 63702541)
  | 3, 7 => (22157538, 0)
  | 4, 0 => (22157538, 0)
  | 4, 1 => (0, 63702541)
  | 4, 2 => (-4961804, 0)
  | 4, 3 => (0, -1798698)
  | 4, 4 => (895375, 0)
  | 4, 5 => (0, 58084053)
  | 4, 6 => (44102201, 0)
  | 4, 7 => (0, 10179012)
  | 5, 0 => (0, 53523528)
  | 5, 1 => (-26906467, 0)
  | 5, 2 => (0, 3819792)
  | 5, 3 => (-4961804, 0)
  | 5, 4 => (0, 58084053)
  | 5, 5 => (49959377, 0)
  | 5, 6 => (0, 4560522)
  | 5, 7 => (21944663, 0)
  | 6, 0 => (-49064003, 0)
  | 6, 1 => (0, -6359220)
  | 6, 2 => (-26906467, 0)
  | 6, 3 => (0, 63702541)
  | 6, 4 => (44102201, 0)
  | 6, 5 => (0, 4560522)
  | 6, 6 => (27801840, 0)
  | 6, 7 => (0, -5618490)
  | 7, 0 => (0, -59882752)
  | 7, 1 => (-49064003, 0)
  | 7, 2 => (0, 53523528)
  | 7, 3 => (22157538, 0)
  | 7, 4 => (0, 10179012)
  | 7, 5 => (21944663, 0)
  | 7, 6 => (0, -5618490)
  | _, _ => (5857178, 0)

private def Q_9 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (5405890, 0)
  | 0, 1 => (0, 6576707)
  | 0, 2 => (12491327, 0)
  | 0, 3 => (0, 22385781)
  | 0, 4 => (-9244191, 0)
  | 0, 5 => (0, 34546967)
  | 0, 6 => (-35729661, 0)
  | 0, 7 => (0, -81943942)
  | 1, 0 => (0, 6576707)
  | 1, 1 => (17897215, 0)
  | 1, 2 => (0, 28962487)
  | 1, 3 => (3247134, 0)
  | 1, 4 => (0, 56932749)
  | 1, 5 => (-44973854, 0)
  | 1, 6 => (0, -47396972)
  | 1, 7 => (-35729660, 0)
  | 2, 0 => (12491326, 0)
  | 2, 1 => (0, 28962488)
  | 2, 2 => (8653022, 0)
  | 2, 3 => (0, 63509457)
  | 2, 4 => (-32482528, 0)
  | 2, 5 => (0, -25011192)
  | 2, 6 => (-44973855, 0)
  | 2, 7 => (0, 34546968)
  | 3, 0 => (0, 22385781)
  | 3, 1 => (3247135, 0)
  | 3, 2 => (0, 63509456)
  | 3, 3 => (-27076639, 0)
  | 3, 4 => (0, -18434485)
  | 3, 5 => (-32482529, 0)
  | 3, 6 => (0, 56932748)
  | 3, 7 => (-9244191, 0)
  | 4, 0 => (-9244191, 0)
  | 4, 1 => (0, 56932748)
  | 4, 2 => (-32482529, 0)
  | 4, 3 => (0, -18434485)
  | 4, 4 => (-27076639, 0)
  | 4, 5 => (0, 63509456)
  | 4, 6 => (3247135, 0)
  | 4, 7 => (0, 22385781)
  | 5, 0 => (0, 34546968)
  | 5, 1 => (-44973855, 0)
  | 5, 2 => (0, -25011192)
  | 5, 3 => (-32482528, 0)
  | 5, 4 => (0, 63509457)
  | 5, 5 => (8653022, 0)
  | 5, 6 => (0, 28962488)
  | 5, 7 => (12491326, 0)
  | 6, 0 => (-35729660, 0)
  | 6, 1 => (0, -47396972)
  | 6, 2 => (-44973854, 0)
  | 6, 3 => (0, 56932749)
  | 6, 4 => (3247134, 0)
  | 6, 5 => (0, 28962487)
  | 6, 6 => (17897215, 0)
  | 6, 7 => (0, 6576707)
  | 7, 0 => (0, -81943942)
  | 7, 1 => (-35729661, 0)
  | 7, 2 => (0, 34546967)
  | 7, 3 => (-9244191, 0)
  | 7, 4 => (0, 22385781)
  | 7, 5 => (12491327, 0)
  | 7, 6 => (0, 6576707)
  | _, _ => (5405890, 0)

private def Q_12 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-5578825, 0)
  | 0, 1 => (0, 816286)
  | 0, 2 => (-1826247, 0)
  | 0, 3 => (0, -27334161)
  | 0, 4 => (-32157108, 0)
  | 0, 5 => (0, 14682861)
  | 0, 6 => (69438750, 0)
  | 0, 7 => (0, -56091995)
  | 1, 0 => (0, 816286)
  | 1, 1 => (-7405072, 0)
  | 1, 2 => (0, -26517874)
  | 1, 3 => (-33983356, 0)
  | 1, 4 => (0, -12651299)
  | 1, 5 => (37281642, 0)
  | 1, 6 => (0, -41409136)
  | 1, 7 => (69438749, 0)
  | 2, 0 => (-1826247, 0)
  | 2, 1 => (0, -26517873)
  | 2, 2 => (-39562179, 0)
  | 2, 3 => (0, -11835014)
  | 2, 4 => (35455394, 0)
  | 2, 5 => (0, -68743295)
  | 2, 6 => (37281642, 0)
  | 2, 7 => (0, 14682862)
  | 3, 0 => (0, -27334161)
  | 3, 1 => (-33983355, 0)
  | 3, 2 => (0, -11835014)
  | 3, 3 => (29876570, 0)
  | 3, 4 => (0, -67927011)
  | 3, 5 => (35455394, 0)
  | 3, 6 => (0, -12651299)
  | 3, 7 => (-32157108, 0)
  | 4, 0 => (-32157108, 0)
  | 4, 1 => (0, -12651299)
  | 4, 2 => (35455394, 0)
  | 4, 3 => (0, -67927011)
  | 4, 4 => (29876570, 0)
  | 4, 5 => (0, -11835014)
  | 4, 6 => (-33983355, 0)
  | 4, 7 => (0, -27334161)
  | 5, 0 => (0, 14682862)
  | 5, 1 => (37281642, 0)
  | 5, 2 => (0, -68743295)
  | 5, 3 => (35455394, 0)
  | 5, 4 => (0, -11835014)
  | 5, 5 => (-39562179, 0)
  | 5, 6 => (0, -26517873)
  | 5, 7 => (-1826247, 0)
  | 6, 0 => (69438749, 0)
  | 6, 1 => (0, -41409136)
  | 6, 2 => (37281642, 0)
  | 6, 3 => (0, -12651299)
  | 6, 4 => (-33983356, 0)
  | 6, 5 => (0, -26517874)
  | 6, 6 => (-7405072, 0)
  | 6, 7 => (0, 816286)
  | 7, 0 => (0, -56091995)
  | 7, 1 => (69438750, 0)
  | 7, 2 => (0, 14682861)
  | 7, 3 => (-32157108, 0)
  | 7, 4 => (0, -27334161)
  | 7, 5 => (-1826247, 0)
  | 7, 6 => (0, 816286)
  | _, _ => (-5578825, 0)

private def Q_16 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-31717841, 0)
  | 0, 1 => (0, 35813418)
  | 0, 2 => (48701455, 0)
  | 0, 3 => (0, -36622025)
  | 0, 4 => (-42461908, 0)
  | 0, 5 => (0, 29211258)
  | 0, 6 => (-25294073, 0)
  | 0, 7 => (0, 26500386)
  | 1, 0 => (0, 35813418)
  | 1, 1 => (16983616, 0)
  | 1, 2 => (0, -808606)
  | 1, 3 => (6239546, 0)
  | 1, 4 => (0, -7410767)
  | 1, 5 => (-67755984, 0)
  | 1, 6 => (0, 55711647)
  | 1, 7 => (-25294073, 0)
  | 2, 0 => (48701455, 0)
  | 2, 1 => (0, -808606)
  | 2, 2 => (-25478294, 0)
  | 2, 3 => (0, 28402652)
  | 2, 4 => (-19054528, 0)
  | 2, 5 => (0, 19089620)
  | 2, 6 => (-67755984, 0)
  | 2, 7 => (0, 29211258)
  | 3, 0 => (0, -36622025)
  | 3, 1 => (6239546, 0)
  | 3, 2 => (0, 28402652)
  | 3, 3 => (-50772367, 0)
  | 3, 4 => (0, 54903038)
  | 3, 5 => (-19054528, 0)
  | 3, 6 => (0, -7410767)
  | 3, 7 => (-42461908, 0)
  | 4, 0 => (-42461908, 0)
  | 4, 1 => (0, -7410767)
  | 4, 2 => (-19054528, 0)
  | 4, 3 => (0, 54903038)
  | 4, 4 => (-50772367, 0)
  | 4, 5 => (0, 28402652)
  | 4, 6 => (6239546, 0)
  | 4, 7 => (0, -36622025)
  | 5, 0 => (0, 29211258)
  | 5, 1 => (-67755984, 0)
  | 5, 2 => (0, 19089620)
  | 5, 3 => (-19054528, 0)
  | 5, 4 => (0, 28402652)
  | 5, 5 => (-25478294, 0)
  | 5, 6 => (0, -808606)
  | 5, 7 => (48701455, 0)
  | 6, 0 => (-25294073, 0)
  | 6, 1 => (0, 55711647)
  | 6, 2 => (-67755984, 0)
  | 6, 3 => (0, -7410767)
  | 6, 4 => (6239546, 0)
  | 6, 5 => (0, -808606)
  | 6, 6 => (16983616, 0)
  | 6, 7 => (0, 35813418)
  | 7, 0 => (0, 26500386)
  | 7, 1 => (-25294073, 0)
  | 7, 2 => (0, 29211258)
  | 7, 3 => (-42461908, 0)
  | 7, 4 => (0, -36622025)
  | 7, 5 => (48701455, 0)
  | 7, 6 => (0, 35813418)
  | _, _ => (-31717841, 0)

private def Q_19 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-80428058, 0)
  | 0, 1 => (0, 12661771)
  | 0, 2 => (34562555, 0)
  | 0, 3 => (0, 3295640)
  | 0, 4 => (17563663, 0)
  | 0, 5 => (0, -39612346)
  | 0, 6 => (-1725502, 0)
  | 0, 7 => (0, -16881245)
  | 1, 0 => (0, 12661771)
  | 1, 1 => (-45865502, 0)
  | 1, 2 => (0, 15957412)
  | 1, 3 => (52126219, 0)
  | 1, 4 => (0, -36316705)
  | 1, 5 => (15838163, 0)
  | 1, 6 => (0, -56493592)
  | 1, 7 => (-1725501, 0)
  | 2, 0 => (34562556, 0)
  | 2, 1 => (0, 15957414)
  | 2, 2 => (-28301838, 0)
  | 2, 3 => (0, -23654933)
  | 2, 4 => (50400719, 0)
  | 2, 5 => (0, -53197950)
  | 2, 6 => (15838162, 0)
  | 2, 7 => (0, -39612346)
  | 3, 0 => (0, 3295641)
  | 3, 1 => (52126219, 0)
  | 3, 2 => (0, -23654933)
  | 3, 3 => (-30027340, 0)
  | 3, 4 => (0, -40536179)
  | 3, 5 => (50400720, 0)
  | 3, 6 => (0, -36316707)
  | 3, 7 => (17563662, 0)
  | 4, 0 => (17563662, 0)
  | 4, 1 => (0, -36316707)
  | 4, 2 => (50400720, 0)
  | 4, 3 => (0, -40536179)
  | 4, 4 => (-30027340, 0)
  | 4, 5 => (0, -23654933)
  | 4, 6 => (52126219, 0)
  | 4, 7 => (0, 3295641)
  | 5, 0 => (0, -39612346)
  | 5, 1 => (15838162, 0)
  | 5, 2 => (0, -53197950)
  | 5, 3 => (50400719, 0)
  | 5, 4 => (0, -23654933)
  | 5, 5 => (-28301838, 0)
  | 5, 6 => (0, 15957414)
  | 5, 7 => (34562556, 0)
  | 6, 0 => (-1725501, 0)
  | 6, 1 => (0, -56493592)
  | 6, 2 => (15838163, 0)
  | 6, 3 => (0, -36316705)
  | 6, 4 => (52126219, 0)
  | 6, 5 => (0, 15957412)
  | 6, 6 => (-45865502, 0)
  | 6, 7 => (0, 12661771)
  | 7, 0 => (0, -16881245)
  | 7, 1 => (-1725502, 0)
  | 7, 2 => (0, -39612346)
  | 7, 3 => (17563663, 0)
  | 7, 4 => (0, 3295640)
  | 7, 5 => (34562555, 0)
  | 7, 6 => (0, 12661771)
  | _, _ => (-80428058, 0)

private def Q_23 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-10965948, 0)
  | 0, 1 => (0, -63364448)
  | 0, 2 => (20973765, 0)
  | 0, 3 => (0, 46678571)
  | 0, 4 => (-51802192, 0)
  | 0, 5 => (0, -351750)
  | 0, 6 => (7494239, 0)
  | 0, 7 => (0, 22497796)
  | 1, 0 => (0, -63364447)
  | 1, 1 => (10007814, 0)
  | 1, 2 => (0, -16685878)
  | 1, 3 => (-30828429, 0)
  | 1, 4 => (0, 46326822)
  | 1, 5 => (-44307954, 0)
  | 1, 6 => (0, 22146047)
  | 1, 7 => (7494239, 0)
  | 2, 0 => (20973762, 0)
  | 2, 1 => (0, -16685877)
  | 2, 2 => (-41794377, 0)
  | 2, 3 => (0, -17037627)
  | 2, 4 => (-23334191, 0)
  | 2, 5 => (0, 68824617)
  | 2, 6 => (-44307953, 0)
  | 2, 7 => (0, -351750)
  | 3, 0 => (0, 46678571)
  | 3, 1 => (-30828429, 0)
  | 3, 2 => (0, -17037626)
  | 3, 3 => (-34300140, 0)
  | 3, 4 => (0, 5460169)
  | 3, 5 => (-23334193, 0)
  | 3, 6 => (0, 46326822)
  | 3, 7 => (-51802192, 0)
  | 4, 0 => (-51802192, 0)
  | 4, 1 => (0, 46326822)
  | 4, 2 => (-23334193, 0)
  | 4, 3 => (0, 5460169)
  | 4, 4 => (-34300140, 0)
  | 4, 5 => (0, -17037626)
  | 4, 6 => (-30828429, 0)
  | 4, 7 => (0, 46678571)
  | 5, 0 => (0, -351750)
  | 5, 1 => (-44307953, 0)
  | 5, 2 => (0, 68824617)
  | 5, 3 => (-23334191, 0)
  | 5, 4 => (0, -17037627)
  | 5, 5 => (-41794377, 0)
  | 5, 6 => (0, -16685877)
  | 5, 7 => (20973762, 0)
  | 6, 0 => (7494239, 0)
  | 6, 1 => (0, 22146047)
  | 6, 2 => (-44307954, 0)
  | 6, 3 => (0, 46326822)
  | 6, 4 => (-30828429, 0)
  | 6, 5 => (0, -16685878)
  | 6, 6 => (10007814, 0)
  | 6, 7 => (0, -63364447)
  | 7, 0 => (0, 22497796)
  | 7, 1 => (7494239, 0)
  | 7, 2 => (0, -351750)
  | 7, 3 => (-51802192, 0)
  | 7, 4 => (0, 46678571)
  | 7, 5 => (20973765, 0)
  | 7, 6 => (0, -63364448)
  | _, _ => (-10965948, 0)

private def Q_24 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (17805569, 0)
  | 0, 1 => (0, -48493903)
  | 0, 2 => (30621715, 0)
  | 0, 3 => (0, 29599039)
  | 0, 4 => (-64117137, 0)
  | 0, 5 => (0, -28343182)
  | 0, 6 => (2462698, 0)
  | 0, 7 => (0, 24435647)
  | 1, 0 => (0, -48493902)
  | 1, 1 => (48427284, 0)
  | 1, 2 => (0, -18894863)
  | 1, 3 => (-33495422, 0)
  | 1, 4 => (0, 1255858)
  | 1, 5 => (-61654438, 0)
  | 1, 6 => (0, -3907535)
  | 1, 7 => (2462698, 0)
  | 2, 0 => (30621715, 0)
  | 2, 1 => (0, -18894864)
  | 2, 2 => (-15689851, 0)
  | 2, 3 => (0, -47238045)
  | 2, 4 => (-31032725, 0)
  | 2, 5 => (0, 25691501)
  | 2, 6 => (-61654437, 0)
  | 2, 7 => (0, -28343182)
  | 3, 0 => (0, 29599039)
  | 3, 1 => (-33495422, 0)
  | 3, 2 => (0, -47238046)
  | 3, 3 => (-13227155, 0)
  | 3, 4 => (0, -22802400)
  | 3, 5 => (-31032725, 0)
  | 3, 6 => (0, 1255858)
  | 3, 7 => (-64117137, 0)
  | 4, 0 => (-64117137, 0)
  | 4, 1 => (0, 1255858)
  | 4, 2 => (-31032725, 0)
  | 4, 3 => (0, -22802400)
  | 4, 4 => (-13227155, 0)
  | 4, 5 => (0, -47238046)
  | 4, 6 => (-33495422, 0)
  | 4, 7 => (0, 29599039)
  | 5, 0 => (0, -28343182)
  | 5, 1 => (-61654437, 0)
  | 5, 2 => (0, 25691501)
  | 5, 3 => (-31032725, 0)
  | 5, 4 => (0, -47238045)
  | 5, 5 => (-15689851, 0)
  | 5, 6 => (0, -18894864)
  | 5, 7 => (30621715, 0)
  | 6, 0 => (2462698, 0)
  | 6, 1 => (0, -3907535)
  | 6, 2 => (-61654438, 0)
  | 6, 3 => (0, 1255858)
  | 6, 4 => (-33495422, 0)
  | 6, 5 => (0, -18894863)
  | 6, 6 => (48427284, 0)
  | 6, 7 => (0, -48493902)
  | 7, 0 => (0, 24435647)
  | 7, 1 => (2462698, 0)
  | 7, 2 => (0, -28343182)
  | 7, 3 => (-64117137, 0)
  | 7, 4 => (0, 29599039)
  | 7, 5 => (30621715, 0)
  | 7, 6 => (0, -48493903)
  | _, _ => (17805569, 0)

private def Q_27 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (19081004, 0)
  | 0, 1 => (0, 41307856)
  | 0, 2 => (7267229, 0)
  | 0, 3 => (0, 14312091)
  | 0, 4 => (-3419319, 0)
  | 0, 5 => (0, -58669694)
  | 0, 6 => (36991745, 0)
  | 0, 7 => (0, 53382689)
  | 1, 0 => (0, 41307856)
  | 1, 1 => (26348239, 0)
  | 1, 2 => (0, 55619951)
  | 1, 3 => (3847913, 0)
  | 1, 4 => (0, -44357603)
  | 1, 5 => (33572428, 0)
  | 1, 6 => (0, -5287008)
  | 1, 7 => (36991745, 0)
  | 2, 0 => (7267231, 0)
  | 2, 1 => (0, 55619950)
  | 2, 2 => (22928918, 0)
  | 2, 3 => (0, -3049745)
  | 2, 4 => (40839658, 0)
  | 2, 5 => (0, 9025087)
  | 2, 6 => (33572427, 0)
  | 2, 7 => (0, -58669696)
  | 3, 0 => (0, 14312094)
  | 3, 1 => (3847912, 0)
  | 3, 2 => (0, -3049746)
  | 3, 3 => (59920664, 0)
  | 3, 4 => (0, 50332942)
  | 3, 5 => (40839660, 0)
  | 3, 6 => (0, -44357602)
  | 3, 7 => (-3419319, 0)
  | 4, 0 => (-3419319, 0)
  | 4, 1 => (0, -44357602)
  | 4, 2 => (40839660, 0)
  | 4, 3 => (0, 50332942)
  | 4, 4 => (59920664, 0)
  | 4, 5 => (0, -3049746)
  | 4, 6 => (3847912, 0)
  | 4, 7 => (0, 14312094)
  | 5, 0 => (0, -58669696)
  | 5, 1 => (33572427, 0)
  | 5, 2 => (0, 9025087)
  | 5, 3 => (40839658, 0)
  | 5, 4 => (0, -3049745)
  | 5, 5 => (22928918, 0)
  | 5, 6 => (0, 55619950)
  | 5, 7 => (7267231, 0)
  | 6, 0 => (36991745, 0)
  | 6, 1 => (0, -5287008)
  | 6, 2 => (33572428, 0)
  | 6, 3 => (0, -44357603)
  | 6, 4 => (3847913, 0)
  | 6, 5 => (0, 55619951)
  | 6, 6 => (26348239, 0)
  | 6, 7 => (0, 41307856)
  | 7, 0 => (0, 53382689)
  | 7, 1 => (36991745, 0)
  | 7, 2 => (0, -58669694)
  | 7, 3 => (-3419319, 0)
  | 7, 4 => (0, 14312091)
  | 7, 5 => (7267229, 0)
  | 7, 6 => (0, 41307856)
  | _, _ => (19081004, 0)

private def Q_30 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-20022924, 0)
  | 0, 1 => (0, -14190585)
  | 0, 2 => (-44764451, 0)
  | 0, 3 => (0, -3866878)
  | 0, 4 => (29180479, 0)
  | 0, 5 => (0, -11533126)
  | 0, 6 => (-26765398, 0)
  | 0, 7 => (0, 75352498)
  | 1, 0 => (0, -14190587)
  | 1, 1 => (-64787376, 0)
  | 1, 2 => (0, -18057467)
  | 1, 3 => (-15583972, 0)
  | 1, 4 => (0, -15400005)
  | 1, 5 => (2415078, 0)
  | 1, 6 => (0, 63819370)
  | 1, 7 => (-26765398, 0)
  | 2, 0 => (-44764450, 0)
  | 2, 1 => (0, -18057465)
  | 2, 2 => (-35606897, 0)
  | 2, 3 => (0, -29590591)
  | 2, 4 => (-42349370, 0)
  | 2, 5 => (0, 59952492)
  | 2, 6 => (2415082, 0)
  | 2, 7 => (0, -11533127)
  | 3, 0 => (0, -3866878)
  | 3, 1 => (-15583973, 0)
  | 3, 2 => (0, -29590592)
  | 3, 3 => (-62372296, 0)
  | 3, 4 => (0, 45761906)
  | 3, 5 => (-42349371, 0)
  | 3, 6 => (0, -15400006)
  | 3, 7 => (29180477, 0)
  | 4, 0 => (29180477, 0)
  | 4, 1 => (0, -15400006)
  | 4, 2 => (-42349371, 0)
  | 4, 3 => (0, 45761906)
  | 4, 4 => (-62372296, 0)
  | 4, 5 => (0, -29590592)
  | 4, 6 => (-15583973, 0)
  | 4, 7 => (0, -3866878)
  | 5, 0 => (0, -11533127)
  | 5, 1 => (2415082, 0)
  | 5, 2 => (0, 59952492)
  | 5, 3 => (-42349370, 0)
  | 5, 4 => (0, -29590591)
  | 5, 5 => (-35606897, 0)
  | 5, 6 => (0, -18057465)
  | 5, 7 => (-44764450, 0)
  | 6, 0 => (-26765398, 0)
  | 6, 1 => (0, 63819370)
  | 6, 2 => (2415078, 0)
  | 6, 3 => (0, -15400005)
  | 6, 4 => (-15583972, 0)
  | 6, 5 => (0, -18057467)
  | 6, 6 => (-64787376, 0)
  | 6, 7 => (0, -14190587)
  | 7, 0 => (0, 75352498)
  | 7, 1 => (-26765398, 0)
  | 7, 2 => (0, -11533126)
  | 7, 3 => (29180479, 0)
  | 7, 4 => (0, -3866878)
  | 7, 5 => (-44764451, 0)
  | 7, 6 => (0, -14190585)
  | _, _ => (-20022924, 0)

private def Q_31 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-5845712, 0)
  | 0, 1 => (0, -39877134)
  | 0, 2 => (-27625424, 0)
  | 0, 3 => (0, -5752784)
  | 0, 4 => (38489466, 0)
  | 0, 5 => (0, -15320876)
  | 0, 6 => (-53510179, 0)
  | 0, 7 => (0, 54771098)
  | 1, 0 => (0, -39877137)
  | 1, 1 => (-33471138, 0)
  | 1, 2 => (0, -45629924)
  | 1, 3 => (10864043, 0)
  | 1, 4 => (0, -21073661)
  | 1, 5 => (-15020713, 0)
  | 1, 6 => (0, 39450223)
  | 1, 7 => (-53510178, 0)
  | 2, 0 => (-27625425, 0)
  | 2, 1 => (0, -45629922)
  | 2, 2 => (5018333, 0)
  | 2, 3 => (0, -60950798)
  | 2, 4 => (-42646136, 0)
  | 2, 5 => (0, 33697435)
  | 2, 6 => (-15020709, 0)
  | 2, 7 => (0, -15320876)
  | 3, 0 => (0, -5752785)
  | 3, 1 => (10864042, 0)
  | 3, 2 => (0, -60950798)
  | 3, 3 => (-48491849, 0)
  | 3, 4 => (0, -6179699)
  | 3, 5 => (-42646136, 0)
  | 3, 6 => (0, -21073662)
  | 3, 7 => (38489466, 0)
  | 4, 0 => (38489466, 0)
  | 4, 1 => (0, -21073662)
  | 4, 2 => (-42646136, 0)
  | 4, 3 => (0, -6179699)
  | 4, 4 => (-48491849, 0)
  | 4, 5 => (0, -60950798)
  | 4, 6 => (10864042, 0)
  | 4, 7 => (0, -5752785)
  | 5, 0 => (0, -15320876)
  | 5, 1 => (-15020709, 0)
  | 5, 2 => (0, 33697435)
  | 5, 3 => (-42646136, 0)
  | 5, 4 => (0, -60950798)
  | 5, 5 => (5018333, 0)
  | 5, 6 => (0, -45629922)
  | 5, 7 => (-27625425, 0)
  | 6, 0 => (-53510178, 0)
  | 6, 1 => (0, 39450223)
  | 6, 2 => (-15020713, 0)
  | 6, 3 => (0, -21073661)
  | 6, 4 => (10864043, 0)
  | 6, 5 => (0, -45629924)
  | 6, 6 => (-33471138, 0)
  | 6, 7 => (0, -39877137)
  | 7, 0 => (0, 54771098)
  | 7, 1 => (-53510179, 0)
  | 7, 2 => (0, -15320876)
  | 7, 3 => (38489466, 0)
  | 7, 4 => (0, -5752784)
  | 7, 5 => (-27625424, 0)
  | 7, 6 => (0, -39877134)
  | _, _ => (-5845712, 0)

private def Q_32 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (16413152, 0)
  | 0, 1 => (0, -45396074)
  | 0, 2 => (-5252384, 0)
  | 0, 3 => (0, 8019655)
  | 0, 4 => (48337708, 0)
  | 0, 5 => (0, -23648073)
  | 0, 6 => (-63841403, 0)
  | 0, 7 => (0, 24625392)
  | 1, 0 => (0, -45396074)
  | 1, 1 => (11160768, 0)
  | 1, 2 => (0, -37376424)
  | 1, 3 => (43085325, 0)
  | 1, 4 => (0, -15628419)
  | 1, 5 => (-15503693, 0)
  | 1, 6 => (0, 977322)
  | 1, 7 => (-63841403, 0)
  | 2, 0 => (-5252384, 0)
  | 2, 1 => (0, -37376424)
  | 2, 2 => (59498479, 0)
  | 2, 3 => (0, -61024493)
  | 2, 4 => (-20756076, 0)
  | 2, 5 => (0, 8996972)
  | 2, 6 => (-15503693, 0)
  | 2, 7 => (0, -23648073)
  | 3, 0 => (0, 8019655)
  | 3, 1 => (43085325, 0)
  | 3, 2 => (0, -61024493)
  | 3, 3 => (-4342926, 0)
  | 3, 4 => (0, -36399102)
  | 3, 5 => (-20756076, 0)
  | 3, 6 => (0, -15628419)
  | 3, 7 => (48337708, 0)
  | 4, 0 => (48337708, 0)
  | 4, 1 => (0, -15628419)
  | 4, 2 => (-20756076, 0)
  | 4, 3 => (0, -36399102)
  | 4, 4 => (-4342926, 0)
  | 4, 5 => (0, -61024493)
  | 4, 6 => (43085325, 0)
  | 4, 7 => (0, 8019655)
  | 5, 0 => (0, -23648073)
  | 5, 1 => (-15503693, 0)
  | 5, 2 => (0, 8996972)
  | 5, 3 => (-20756076, 0)
  | 5, 4 => (0, -61024493)
  | 5, 5 => (59498479, 0)
  | 5, 6 => (0, -37376424)
  | 5, 7 => (-5252384, 0)
  | 6, 0 => (-63841403, 0)
  | 6, 1 => (0, 977322)
  | 6, 2 => (-15503693, 0)
  | 6, 3 => (0, -15628419)
  | 6, 4 => (43085325, 0)
  | 6, 5 => (0, -37376424)
  | 6, 6 => (11160768, 0)
  | 6, 7 => (0, -45396074)
  | 7, 0 => (0, 24625392)
  | 7, 1 => (-63841403, 0)
  | 7, 2 => (0, -23648073)
  | 7, 3 => (48337708, 0)
  | 7, 4 => (0, 8019655)
  | 7, 5 => (-5252384, 0)
  | 7, 6 => (0, -45396074)
  | _, _ => (16413152, 0)

private def Q_34 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (46577350, 0)
  | 0, 1 => (0, -10357452)
  | 0, 2 => (-8748657, 0)
  | 0, 3 => (0, 57805233)
  | 0, 4 => (42221540, 0)
  | 0, 5 => (0, -26908701)
  | 0, 6 => (-31872147, 0)
  | 0, 7 => (0, -27977077)
  | 1, 0 => (0, -10357453)
  | 1, 1 => (37828692, 0)
  | 1, 2 => (0, 47447780)
  | 1, 3 => (33472881, 0)
  | 1, 4 => (0, 30896533)
  | 1, 5 => (10349396, 0)
  | 1, 6 => (0, -54885777)
  | 1, 7 => (-31872145, 0)
  | 2, 0 => (-8748659, 0)
  | 2, 1 => (0, 47447779)
  | 2, 2 => (80050233, 0)
  | 2, 3 => (0, 20539079)
  | 2, 4 => (1600738, 0)
  | 2, 5 => (0, 2919456)
  | 2, 6 => (10349394, 0)
  | 2, 7 => (0, -26908702)
  | 3, 0 => (0, 57805233)
  | 3, 1 => (33472883, 0)
  | 3, 2 => (0, 20539082)
  | 3, 3 => (48178086, 0)
  | 3, 4 => (0, -7437996)
  | 3, 5 => (1600736, 0)
  | 3, 6 => (0, 30896532)
  | 3, 7 => (42221541, 0)
  | 4, 0 => (42221541, 0)
  | 4, 1 => (0, 30896532)
  | 4, 2 => (1600736, 0)
  | 4, 3 => (0, -7437996)
  | 4, 4 => (48178086, 0)
  | 4, 5 => (0, 20539082)
  | 4, 6 => (33472883, 0)
  | 4, 7 => (0, 57805233)
  | 5, 0 => (0, -26908702)
  | 5, 1 => (10349394, 0)
  | 5, 2 => (0, 2919456)
  | 5, 3 => (1600738, 0)
  | 5, 4 => (0, 20539079)
  | 5, 5 => (80050233, 0)
  | 5, 6 => (0, 47447779)
  | 5, 7 => (-8748659, 0)
  | 6, 0 => (-31872145, 0)
  | 6, 1 => (0, -54885777)
  | 6, 2 => (10349396, 0)
  | 6, 3 => (0, 30896533)
  | 6, 4 => (33472881, 0)
  | 6, 5 => (0, 47447780)
  | 6, 6 => (37828692, 0)
  | 6, 7 => (0, -10357453)
  | 7, 0 => (0, -27977077)
  | 7, 1 => (-31872147, 0)
  | 7, 2 => (0, -26908701)
  | 7, 3 => (42221540, 0)
  | 7, 4 => (0, 57805233)
  | 7, 5 => (-8748657, 0)
  | 7, 6 => (0, -10357452)
  | _, _ => (46577350, 0)

private def Q_37 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (50586281, 0)
  | 0, 1 => (0, -13296307)
  | 0, 2 => (-75078427, 0)
  | 0, 3 => (0, 3626465)
  | 0, 4 => (-8355693, 0)
  | 0, 5 => (0, 4311791)
  | 0, 6 => (35010534, 0)
  | 0, 7 => (0, -17325291)
  | 1, 0 => (0, -13296308)
  | 1, 1 => (-24492150, 0)
  | 1, 2 => (0, -9669844)
  | 1, 3 => (-83434118, 0)
  | 1, 4 => (0, 7938254)
  | 1, 5 => (26654842, 0)
  | 1, 6 => (0, -13013504)
  | 1, 7 => (35010532, 0)
  | 2, 0 => (-75078427, 0)
  | 2, 1 => (0, -9669844)
  | 2, 2 => (-32847843, 0)
  | 2, 3 => (0, -5358055)
  | 2, 4 => (-48423588, 0)
  | 2, 5 => (0, -9387040)
  | 2, 6 => (26654841, 0)
  | 2, 7 => (0, 4311791)
  | 3, 0 => (0, 3626465)
  | 3, 1 => (-83434118, 0)
  | 3, 2 => (0, -5358056)
  | 3, 3 => (2162692, 0)
  | 3, 4 => (0, -22683346)
  | 3, 5 => (-48423588, 0)
  | 3, 6 => (0, 7938255)
  | 3, 7 => (-8355691, 0)
  | 4, 0 => (-8355691, 0)
  | 4, 1 => (0, 7938255)
  | 4, 2 => (-48423588, 0)
  | 4, 3 => (0, -22683346)
  | 4, 4 => (2162692, 0)
  | 4, 5 => (0, -5358056)
  | 4, 6 => (-83434118, 0)
  | 4, 7 => (0, 3626465)
  | 5, 0 => (0, 4311791)
  | 5, 1 => (26654841, 0)
  | 5, 2 => (0, -9387040)
  | 5, 3 => (-48423588, 0)
  | 5, 4 => (0, -5358055)
  | 5, 5 => (-32847843, 0)
  | 5, 6 => (0, -9669844)
  | 5, 7 => (-75078427, 0)
  | 6, 0 => (35010532, 0)
  | 6, 1 => (0, -13013504)
  | 6, 2 => (26654842, 0)
  | 6, 3 => (0, 7938254)
  | 6, 4 => (-83434118, 0)
  | 6, 5 => (0, -9669844)
  | 6, 6 => (-24492150, 0)
  | 6, 7 => (0, -13296308)
  | 7, 0 => (0, -17325291)
  | 7, 1 => (35010534, 0)
  | 7, 2 => (0, 4311791)
  | 7, 3 => (-8355693, 0)
  | 7, 4 => (0, 3626465)
  | 7, 5 => (-75078427, 0)
  | 7, 6 => (0, -13296307)
  | _, _ => (50586281, 0)

private def Q_42 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (16984368, 0)
  | 0, 1 => (0, 69487758)
  | 0, 2 => (-4769908, 0)
  | 0, 3 => (0, -30317431)
  | 0, 4 => (23191365, 0)
  | 0, 5 => (0, 28001853)
  | 0, 6 => (-48565940, 0)
  | 0, 7 => (0, -16139616)
  | 1, 0 => (0, 69487758)
  | 1, 1 => (12214462, 0)
  | 1, 2 => (0, 39170328)
  | 1, 3 => (18421458, 0)
  | 1, 4 => (0, -2315577)
  | 1, 5 => (-25374577, 0)
  | 1, 6 => (0, 11862241)
  | 1, 7 => (-48565940, 0)
  | 2, 0 => (-4769909, 0)
  | 2, 1 => (0, 39170324)
  | 2, 2 => (35405823, 0)
  | 2, 3 => (0, 67172180)
  | 2, 4 => (-30144483, 0)
  | 2, 5 => (0, -18455192)
  | 2, 6 => (-25374579, 0)
  | 2, 7 => (0, 28001853)
  | 3, 0 => (0, -30317431)
  | 3, 1 => (18421457, 0)
  | 3, 2 => (0, 67172183)
  | 3, 3 => (-13160115, 0)
  | 3, 4 => (0, 51032568)
  | 3, 5 => (-30144483, 0)
  | 3, 6 => (0, -2315577)
  | 3, 7 => (23191365, 0)
  | 4, 0 => (23191365, 0)
  | 4, 1 => (0, -2315577)
  | 4, 2 => (-30144483, 0)
  | 4, 3 => (0, 51032568)
  | 4, 4 => (-13160115, 0)
  | 4, 5 => (0, 67172183)
  | 4, 6 => (18421457, 0)
  | 4, 7 => (0, -30317431)
  | 5, 0 => (0, 28001853)
  | 5, 1 => (-25374579, 0)
  | 5, 2 => (0, -18455192)
  | 5, 3 => (-30144483, 0)
  | 5, 4 => (0, 67172180)
  | 5, 5 => (35405823, 0)
  | 5, 6 => (0, 39170324)
  | 5, 7 => (-4769909, 0)
  | 6, 0 => (-48565940, 0)
  | 6, 1 => (0, 11862241)
  | 6, 2 => (-25374577, 0)
  | 6, 3 => (0, -2315577)
  | 6, 4 => (18421458, 0)
  | 6, 5 => (0, 39170328)
  | 6, 6 => (12214462, 0)
  | 6, 7 => (0, 69487758)
  | 7, 0 => (0, -16139616)
  | 7, 1 => (-48565940, 0)
  | 7, 2 => (0, 28001853)
  | 7, 3 => (23191365, 0)
  | 7, 4 => (0, -30317431)
  | 7, 5 => (-4769908, 0)
  | 7, 6 => (0, 69487758)
  | _, _ => (16984368, 0)

private def Q_48 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (7436015, 0)
  | 0, 1 => (0, -30643995)
  | 0, 2 => (38053581, 0)
  | 0, 3 => (0, 10912703)
  | 0, 4 => (-26526367, 0)
  | 0, 5 => (0, 65285744)
  | 0, 6 => (8455529, 0)
  | 0, 7 => (0, -49001156)
  | 1, 0 => (0, -30643995)
  | 1, 1 => (45489591, 0)
  | 1, 2 => (0, -19731290)
  | 1, 3 => (11527212, 0)
  | 1, 4 => (0, 76198448)
  | 1, 5 => (-18070839, 0)
  | 1, 6 => (0, 16284592)
  | 1, 7 => (8455529, 0)
  | 2, 0 => (38053581, 0)
  | 2, 1 => (0, -19731291)
  | 2, 2 => (18963225, 0)
  | 2, 3 => (0, 45554454)
  | 2, 4 => (19982739, 0)
  | 2, 5 => (0, 27197296)
  | 2, 6 => (-18070839, 0)
  | 2, 7 => (0, 65285743)
  | 3, 0 => (0, 10912703)
  | 3, 1 => (11527213, 0)
  | 3, 2 => (0, 45554454)
  | 3, 3 => (27418756, 0)
  | 3, 4 => (0, -3446701)
  | 3, 5 => (19982738, 0)
  | 3, 6 => (0, 76198448)
  | 3, 7 => (-26526367, 0)
  | 4, 0 => (-26526367, 0)
  | 4, 1 => (0, 76198448)
  | 4, 2 => (19982738, 0)
  | 4, 3 => (0, -3446701)
  | 4, 4 => (27418756, 0)
  | 4, 5 => (0, 45554454)
  | 4, 6 => (11527213, 0)
  | 4, 7 => (0, 10912703)
  | 5, 0 => (0, 65285743)
  | 5, 1 => (-18070839, 0)
  | 5, 2 => (0, 27197296)
  | 5, 3 => (19982739, 0)
  | 5, 4 => (0, 45554454)
  | 5, 5 => (18963225, 0)
  | 5, 6 => (0, -19731291)
  | 5, 7 => (38053581, 0)
  | 6, 0 => (8455529, 0)
  | 6, 1 => (0, 16284592)
  | 6, 2 => (-18070839, 0)
  | 6, 3 => (0, 76198448)
  | 6, 4 => (11527212, 0)
  | 6, 5 => (0, -19731290)
  | 6, 6 => (45489591, 0)
  | 6, 7 => (0, -30643995)
  | 7, 0 => (0, -49001156)
  | 7, 1 => (8455529, 0)
  | 7, 2 => (0, 65285744)
  | 7, 3 => (-26526367, 0)
  | 7, 4 => (0, 10912703)
  | 7, 5 => (38053581, 0)
  | 7, 6 => (0, -30643995)
  | _, _ => (7436015, 0)

private def Q_53 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-48495078, 0)
  | 0, 1 => (0, 38276787)
  | 0, 2 => (24735667, 0)
  | 0, 3 => (0, -43167877)
  | 0, 4 => (-11293112, 0)
  | 0, 5 => (0, -3429835)
  | 0, 6 => (57415479, 0)
  | 0, 7 => (0, 16491124)
  | 1, 0 => (0, 38276786)
  | 1, 1 => (-23759408, 0)
  | 1, 2 => (0, -4891086)
  | 1, 3 => (13442556, 0)
  | 1, 4 => (0, -46597709)
  | 1, 5 => (46122366, 0)
  | 1, 6 => (0, 13061286)
  | 1, 7 => (57415477, 0)
  | 2, 0 => (24735668, 0)
  | 2, 1 => (0, -4891085)
  | 2, 2 => (-35052519, 0)
  | 2, 3 => (0, -8320923)
  | 2, 4 => (70858036, 0)
  | 2, 5 => (0, -30106585)
  | 2, 6 => (46122367, 0)
  | 2, 7 => (0, -3429834)
  | 3, 0 => (0, -43167875)
  | 3, 1 => (13442556, 0)
  | 3, 2 => (0, -8320922)
  | 3, 3 => (22362959, 0)
  | 3, 4 => (0, 8170200)
  | 3, 5 => (70858037, 0)
  | 3, 6 => (0, -46597708)
  | 3, 7 => (-11293113, 0)
  | 4, 0 => (-11293113, 0)
  | 4, 1 => (0, -46597708)
  | 4, 2 => (70858037, 0)
  | 4, 3 => (0, 8170200)
  | 4, 4 => (22362959, 0)
  | 4, 5 => (0, -8320922)
  | 4, 6 => (13442556, 0)
  | 4, 7 => (0, -43167875)
  | 5, 0 => (0, -3429834)
  | 5, 1 => (46122367, 0)
  | 5, 2 => (0, -30106585)
  | 5, 3 => (70858036, 0)
  | 5, 4 => (0, -8320923)
  | 5, 5 => (-35052519, 0)
  | 5, 6 => (0, -4891085)
  | 5, 7 => (24735668, 0)
  | 6, 0 => (57415477, 0)
  | 6, 1 => (0, 13061286)
  | 6, 2 => (46122366, 0)
  | 6, 3 => (0, -46597709)
  | 6, 4 => (13442556, 0)
  | 6, 5 => (0, -4891086)
  | 6, 6 => (-23759408, 0)
  | 6, 7 => (0, 38276786)
  | 7, 0 => (0, 16491124)
  | 7, 1 => (57415479, 0)
  | 7, 2 => (0, -3429835)
  | 7, 3 => (-11293112, 0)
  | 7, 4 => (0, -43167877)
  | 7, 5 => (24735667, 0)
  | 7, 6 => (0, 38276787)
  | _, _ => (-48495078, 0)

private def Q_55 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-70857684, 0)
  | 0, 1 => (0, 4039255)
  | 0, 2 => (32799202, 0)
  | 0, 3 => (0, -14374330)
  | 0, 4 => (893451, 0)
  | 0, 5 => (0, 32035418)
  | 0, 6 => (262421, 0)
  | 0, 7 => (0, 51510431)
  | 1, 0 => (0, 4039255)
  | 1, 1 => (-38058483, 0)
  | 1, 2 => (0, -10335073)
  | 1, 3 => (33692653, 0)
  | 1, 4 => (0, 17661093)
  | 1, 5 => (1155869, 0)
  | 1, 6 => (0, 83545853)
  | 1, 7 => (262419, 0)
  | 2, 0 => (32799204, 0)
  | 2, 1 => (0, -10335071)
  | 2, 2 => (-37165034, 0)
  | 2, 3 => (0, 21700348)
  | 2, 4 => (33955071, 0)
  | 2, 5 => (0, 69171526)
  | 2, 6 => (1155871, 0)
  | 2, 7 => (0, 32035418)
  | 3, 0 => (0, -14374329)
  | 3, 1 => (33692650, 0)
  | 3, 2 => (0, 21700349)
  | 3, 3 => (-36902611, 0)
  | 3, 4 => (0, 73210779)
  | 3, 5 => (33955071, 0)
  | 3, 6 => (0, 17661092)
  | 3, 7 => (893450, 0)
  | 4, 0 => (893450, 0)
  | 4, 1 => (0, 17661092)
  | 4, 2 => (33955071, 0)
  | 4, 3 => (0, 73210779)
  | 4, 4 => (-36902611, 0)
  | 4, 5 => (0, 21700349)
  | 4, 6 => (33692650, 0)
  | 4, 7 => (0, -14374329)
  | 5, 0 => (0, 32035418)
  | 5, 1 => (1155871, 0)
  | 5, 2 => (0, 69171526)
  | 5, 3 => (33955071, 0)
  | 5, 4 => (0, 21700348)
  | 5, 5 => (-37165034, 0)
  | 5, 6 => (0, -10335071)
  | 5, 7 => (32799204, 0)
  | 6, 0 => (262419, 0)
  | 6, 1 => (0, 83545853)
  | 6, 2 => (1155869, 0)
  | 6, 3 => (0, 17661093)
  | 6, 4 => (33692653, 0)
  | 6, 5 => (0, -10335073)
  | 6, 6 => (-38058483, 0)
  | 6, 7 => (0, 4039255)
  | 7, 0 => (0, 51510431)
  | 7, 1 => (262421, 0)
  | 7, 2 => (0, 32035418)
  | 7, 3 => (893451, 0)
  | 7, 4 => (0, -14374330)
  | 7, 5 => (32799202, 0)
  | 7, 6 => (0, 4039255)
  | _, _ => (-70857684, 0)

private def Q_58 (u v : Fin 8) : ℤ × ℤ :=
  match u.val, v.val with
  | 0, 0 => (-45164714, 0)
  | 0, 1 => (0, -27634993)
  | 0, 2 => (46516226, 0)
  | 0, 3 => (0, 30003238)
  | 0, 4 => (-13177259, 0)
  | 0, 5 => (0, -45269433)
  | 0, 6 => (-42818314, 0)
  | 0, 7 => (0, -8725174)
  | 1, 0 => (0, -27634991)
  | 1, 1 => (1351512, 0)
  | 1, 2 => (0, 2368245)
  | 1, 3 => (33338964, 0)
  | 1, 4 => (0, -15266191)
  | 1, 5 => (-55995571, 0)
  | 1, 6 => (0, -53994603)
  | 1, 7 => (-42818313, 0)
  | 2, 0 => (46516223, 0)
  | 2, 1 => (0, 2368246)
  | 2, 2 => (-11825745, 0)
  | 2, 3 => (0, -42901183)
  | 2, 4 => (-9479344, 0)
  | 2, 5 => (0, -23991369)
  | 2, 6 => (-55995571, 0)
  | 2, 7 => (0, -45269432)
  | 3, 0 => (0, 30003239)
  | 3, 1 => (33338967, 0)
  | 3, 2 => (0, -42901185)
  | 3, 3 => (-54644060, 0)
  | 3, 4 => (0, -51626360)
  | 3, 5 => (-9479348, 0)
  | 3, 6 => (0, -15266193)
  | 3, 7 => (-13177259, 0)
  | 4, 0 => (-13177259, 0)
  | 4, 1 => (0, -15266193)
  | 4, 2 => (-9479348, 0)
  | 4, 3 => (0, -51626360)
  | 4, 4 => (-54644060, 0)
  | 4, 5 => (0, -42901185)
  | 4, 6 => (33338967, 0)
  | 4, 7 => (0, 30003239)
  | 5, 0 => (0, -45269432)
  | 5, 1 => (-55995571, 0)
  | 5, 2 => (0, -23991369)
  | 5, 3 => (-9479344, 0)
  | 5, 4 => (0, -42901183)
  | 5, 5 => (-11825745, 0)
  | 5, 6 => (0, 2368246)
  | 5, 7 => (46516223, 0)
  | 6, 0 => (-42818313, 0)
  | 6, 1 => (0, -53994603)
  | 6, 2 => (-55995571, 0)
  | 6, 3 => (0, -15266191)
  | 6, 4 => (33338964, 0)
  | 6, 5 => (0, 2368245)
  | 6, 6 => (1351512, 0)
  | 6, 7 => (0, -27634991)
  | 7, 0 => (0, -8725174)
  | 7, 1 => (-42818314, 0)
  | 7, 2 => (0, -45269433)
  | 7, 3 => (-13177259, 0)
  | 7, 4 => (0, 30003238)
  | 7, 5 => (46516226, 0)
  | 7, 6 => (0, -27634993)
  | _, _ => (-45164714, 0)

private lemma powIntMat_eq_adjP8_pow (k : ℕ) (u v : Fin 8) :
    ((powIntMat k u v : ℤ) : ℂ) = (adjP8 ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    simp only [powIntMat, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    simp only [powIntMat, mulIntMat, pow_succ, Matrix.mul_apply]
    rw [foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Int.cast_mul, ih u w]
    congr 1
    simp only [adjP8Int, adjP8, Matrix.of_apply]
    split_ifs <;> simp

private lemma T11Int_eq_taylor11 (u v : Fin 8) :
    Complex.ofReal (((T11Int u v).1 : ℝ) / (Dscale : ℝ)) +
    Complex.ofReal (((T11Int u v).2 : ℝ) / (Dscale : ℝ)) * Complex.I =
      (Finset.range 12).sum (fun k => ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v) := by
  have hterm : ∀ k : ℕ, k < 12 →
      ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v =
        ((taylorCoeff k * powIntMat k u v : ℤ) : ℂ) / (Dscale : ℂ) * Complex.I ^ k := by
    intro k hk
    have hXk : (Xstep ^ k) u v = (((1 / 2 : ℝ) : ℂ) * Complex.I) ^ k * (adjP8 ^ k) u v := by
      dsimp [Xstep]; rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    rw [hXk, ← powIntMat_eq_adjP8_pow k u v, mul_pow]
    have hdiv : ((k.factorial : ℤ) * (2 : ℤ) ^ k) ∣ Dscale := by
      interval_cases k <;> decide
    have htc : ((taylorCoeff k : ℤ) : ℂ) * ((k.factorial : ℂ) * (2 : ℂ) ^ k) = (Dscale : ℂ) := by
      have hz : taylorCoeff k * ((k.factorial : ℤ) * (2 : ℤ) ^ k) = Dscale := Int.ediv_mul_cancel hdiv
      exact_mod_cast hz
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have htc_ne : ((taylorCoeff k : ℤ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at htc
      exact (by norm_num [Dscale] : (Dscale : ℂ) ≠ 0) htc.symm
    push_cast
    rw [← htc]
    field_simp [hkf, h2, htc_ne]
    rw [one_div, inv_pow]
    field_simp [h2]
  have hsum : (Finset.range 12).sum (fun k => ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v) =
      (Finset.range 12).sum (fun k => ((taylorCoeff k * powIntMat k u v : ℤ) : ℂ) / (Dscale : ℂ) * Complex.I ^ k) :=
    Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
  rw [hsum]
  have hlr : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  simp only [T11Int, hlr, List.foldl_cons, List.foldl_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [Complex.I_sq, hI3]
  ring

private def checkQ1Entry : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun v =>
      let t := T11Int u v
      let dr := t.1 * Sscale - Dscale * (Q_1 u v).1
      let di := t.2 * Sscale - Dscale * (Q_1 u v).2
      decide (|dr| ≤ Dscale ∧ |di| ≤ Dscale)

private lemma checkQ1Entry_true : checkQ1Entry = true := by decide

private lemma frob_Estep_sub_Q1 : frob (Estep ^ 1 - matOfInt Q_1) ≤ (2 : ℝ) / 10000000 := by
  rw [pow_one]
  let T : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun u v =>
    (Finset.range 12).sum (fun k => ((k.factorial : ℂ)⁻¹) * (Xstep ^ k) u v)
  have h1 : frob (Estep - T) ≤ (4 : ℝ) / 100000000 := by
    apply frob_le_of_sq_le (by norm_num)
    dsimp [frobSq]
    have hle : ∀ u v : Fin 8, Complex.normSq ((Estep - T) u v) ≤ ((1 : ℝ) / 200000000) ^ 2 := by
      intro u v
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (Estep_sub_taylor11 u v) 2
    calc Finset.univ.sum (fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq ((Estep - T) u v))
        ≤ Finset.univ.sum (fun _ : Fin 8 => Finset.univ.sum fun _ : Fin 8 => ((1 : ℝ) / 200000000) ^ 2) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle u v
      _ ≤ ((4 : ℝ) / 100000000) ^ 2 := by norm_num
  have h2 : frob (T - matOfInt Q_1) ≤ (12 : ℝ) / 100000000 := by
    apply frob_le_of_sq_le (by norm_num)
    dsimp [frobSq]
    have hentry : ∀ u v : Fin 8, Complex.normSq ((T - matOfInt Q_1) u v) ≤ ((12 : ℝ) / 100000000) ^ 2 / 64 := by
      intro u v
      have hchk := checkQ1Entry_true
      dsimp [checkQ1Entry] at hchk
      rw [List.all_eq_true] at hchk
      have hu := hchk u (List.mem_finRange u)
      rw [List.all_eq_true] at hu
      have hv := hu v (List.mem_finRange v)
      rw [decide_eq_true_eq] at hv
      have hdr : |((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)| ≤ (Dscale : ℝ) := by
        have h' : (|(T11Int u v).1 * Sscale - Dscale * (Q_1 u v).1| : ℝ) ≤ (Dscale : ℝ) := by exact_mod_cast hv.1
        simpa using h'
      have hdi : |((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)| ≤ (Dscale : ℝ) := by
        have h' : (|(T11Int u v).2 * Sscale - Dscale * (Q_1 u v).2| : ℝ) ≤ (Dscale : ℝ) := by exact_mod_cast hv.2
        simpa using h'
      simp only [Matrix.sub_apply, T, Matrix.of_apply, ← T11Int_eq_taylor11 u v, matOfInt]
      have hS : (Sscale : ℝ) ≠ 0 := by norm_num [Sscale]
      have hD : (Dscale : ℝ) ≠ 0 := by norm_num [Dscale]
      have hre : ((Complex.ofReal (((T11Int u v).1 : ℝ) / (Dscale : ℝ)) +
          Complex.ofReal (((T11Int u v).2 : ℝ) / (Dscale : ℝ)) * Complex.I) -
          (Complex.ofReal (((Q_1 u v).1 : ℝ) / (Sscale : ℝ)) +
          Complex.ofReal (((Q_1 u v).2 : ℝ) / (Sscale : ℝ)) * Complex.I)).re =
          (((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ)) := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hS, hD]
      have him : ((Complex.ofReal (((T11Int u v).1 : ℝ) / (Dscale : ℝ)) +
          Complex.ofReal (((T11Int u v).2 : ℝ) / (Dscale : ℝ)) * Complex.I) -
          (Complex.ofReal (((Q_1 u v).1 : ℝ) / (Sscale : ℝ)) +
          Complex.ofReal (((Q_1 u v).2 : ℝ) / (Sscale : ℝ)) * Complex.I)).im =
          (((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ)) := by
        simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hS, hD]
      rw [Complex.normSq_apply, hre, him]
      have hdr2 : (((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)) ^ 2 ≤ (Dscale : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdr 2
      have hdi2 : (((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)) ^ 2 ≤ (Dscale : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdi 2
      have hDS2 : (0 : ℝ) < ((Dscale : ℝ) * (Sscale : ℝ)) ^ 2 := by norm_num [Dscale, Sscale]
      have hEq : ((((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ))) *
          ((((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ))) +
          ((((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ))) *
          ((((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)) / ((Dscale : ℝ) * (Sscale : ℝ))) =
          ((((T11Int u v).1 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).1 : ℝ)) ^ 2 +
           (((T11Int u v).2 : ℝ) * (Sscale : ℝ) - (Dscale : ℝ) * ((Q_1 u v).2 : ℝ)) ^ 2) / (((Dscale : ℝ) * (Sscale : ℝ)) ^ 2) := by ring
      rw [hEq, div_le_iff₀ hDS2]
      norm_num [Dscale, Sscale] at hdr2 hdi2 ⊢
      linarith
    calc Finset.univ.sum (fun u : Fin 8 => Finset.univ.sum fun v : Fin 8 => Complex.normSq ((T - matOfInt Q_1) u v))
        ≤ Finset.univ.sum (fun _ : Fin 8 => Finset.univ.sum fun _ : Fin 8 => ((12 : ℝ) / 100000000) ^ 2 / 64) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry u v
      _ = ((12 : ℝ) / 100000000) ^ 2 := by norm_num
  have htri : frob (Estep - matOfInt Q_1) ≤ frob (Estep - T) + frob (T - matOfInt Q_1) := by
    simpa [sub_add_sub_cancel] using frob_add_le (Estep - T) (T - matOfInt Q_1)
  linarith

private lemma checkMul_2 : checkMulEntry Q_1 Q_1 Q_2 = true := by decide
private lemma frob_Estep_sub_Q2 : frob (Estep ^ 2 - matOfInt Q_2) ≤ (6 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 1) (b := 1) frob_Estep_sub_Q1 frob_Estep_sub_Q1 (frob_of_checkMulEntry checkMul_2)
  norm_num at h ⊢
  linarith

private lemma checkMul_3 : checkMulEntry Q_1 Q_2 Q_3 = true := by decide
private lemma frob_Estep_sub_Q3 : frob (Estep ^ 3 - matOfInt Q_3) ≤ (10 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 1) (b := 2) frob_Estep_sub_Q1 frob_Estep_sub_Q2 (frob_of_checkMulEntry checkMul_3)
  norm_num at h ⊢
  linarith

private lemma checkMul_4 : checkMulEntry Q_2 Q_2 Q_4 = true := by decide
private lemma frob_Estep_sub_Q4 : frob (Estep ^ 4 - matOfInt Q_4) ≤ (14 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 2) (b := 2) frob_Estep_sub_Q2 frob_Estep_sub_Q2 (frob_of_checkMulEntry checkMul_4)
  norm_num at h ⊢
  linarith

private lemma checkMul_5 : checkMulEntry Q_1 Q_4 Q_5 = true := by decide
private lemma frob_Estep_sub_Q5 : frob (Estep ^ 5 - matOfInt Q_5) ≤ (18 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 1) (b := 4) frob_Estep_sub_Q1 frob_Estep_sub_Q4 (frob_of_checkMulEntry checkMul_5)
  norm_num at h ⊢
  linarith

private lemma checkMul_6 : checkMulEntry Q_2 Q_4 Q_6 = true := by decide
private lemma frob_Estep_sub_Q6 : frob (Estep ^ 6 - matOfInt Q_6) ≤ (22 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 2) (b := 4) frob_Estep_sub_Q2 frob_Estep_sub_Q4 (frob_of_checkMulEntry checkMul_6)
  norm_num at h ⊢
  linarith

private lemma checkMul_7 : checkMulEntry Q_3 Q_4 Q_7 = true := by decide
private lemma frob_Estep_sub_Q7 : frob (Estep ^ 7 - matOfInt Q_7) ≤ (26 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 3) (b := 4) frob_Estep_sub_Q3 frob_Estep_sub_Q4 (frob_of_checkMulEntry checkMul_7)
  norm_num at h ⊢
  linarith

private lemma checkMul_8 : checkMulEntry Q_4 Q_4 Q_8 = true := by decide
private lemma frob_Estep_sub_Q8 : frob (Estep ^ 8 - matOfInt Q_8) ≤ (30 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 4) (b := 4) frob_Estep_sub_Q4 frob_Estep_sub_Q4 (frob_of_checkMulEntry checkMul_8)
  norm_num at h ⊢
  linarith

private lemma checkMul_9 : checkMulEntry Q_1 Q_8 Q_9 = true := by decide
private lemma frob_Estep_sub_Q9 : frob (Estep ^ 9 - matOfInt Q_9) ≤ (34 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 1) (b := 8) frob_Estep_sub_Q1 frob_Estep_sub_Q8 (frob_of_checkMulEntry checkMul_9)
  norm_num at h ⊢
  linarith

private lemma checkMul_12 : checkMulEntry Q_4 Q_8 Q_12 = true := by decide
private lemma frob_Estep_sub_Q12 : frob (Estep ^ 12 - matOfInt Q_12) ≤ (46 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 4) (b := 8) frob_Estep_sub_Q4 frob_Estep_sub_Q8 (frob_of_checkMulEntry checkMul_12)
  norm_num at h ⊢
  linarith

private lemma checkMul_16 : checkMulEntry Q_8 Q_8 Q_16 = true := by decide
private lemma frob_Estep_sub_Q16 : frob (Estep ^ 16 - matOfInt Q_16) ≤ (62 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 8) (b := 8) frob_Estep_sub_Q8 frob_Estep_sub_Q8 (frob_of_checkMulEntry checkMul_16)
  norm_num at h ⊢
  linarith

private lemma checkMul_19 : checkMulEntry Q_3 Q_16 Q_19 = true := by decide
private lemma frob_Estep_sub_Q19 : frob (Estep ^ 19 - matOfInt Q_19) ≤ (74 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 3) (b := 16) frob_Estep_sub_Q3 frob_Estep_sub_Q16 (frob_of_checkMulEntry checkMul_19)
  norm_num at h ⊢
  linarith

private lemma checkMul_23 : checkMulEntry Q_7 Q_16 Q_23 = true := by decide
private lemma frob_Estep_sub_Q23 : frob (Estep ^ 23 - matOfInt Q_23) ≤ (90 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 7) (b := 16) frob_Estep_sub_Q7 frob_Estep_sub_Q16 (frob_of_checkMulEntry checkMul_23)
  norm_num at h ⊢
  linarith

private lemma checkMul_24 : checkMulEntry Q_8 Q_16 Q_24 = true := by decide
private lemma frob_Estep_sub_Q24 : frob (Estep ^ 24 - matOfInt Q_24) ≤ (94 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 8) (b := 16) frob_Estep_sub_Q8 frob_Estep_sub_Q16 (frob_of_checkMulEntry checkMul_24)
  norm_num at h ⊢
  linarith

private lemma checkMul_27 : checkMulEntry Q_3 Q_24 Q_27 = true := by decide
private lemma frob_Estep_sub_Q27 : frob (Estep ^ 27 - matOfInt Q_27) ≤ (106 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 3) (b := 24) frob_Estep_sub_Q3 frob_Estep_sub_Q24 (frob_of_checkMulEntry checkMul_27)
  norm_num at h ⊢
  linarith

private lemma checkMul_30 : checkMulEntry Q_6 Q_24 Q_30 = true := by decide
private lemma frob_Estep_sub_Q30 : frob (Estep ^ 30 - matOfInt Q_30) ≤ (118 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 6) (b := 24) frob_Estep_sub_Q6 frob_Estep_sub_Q24 (frob_of_checkMulEntry checkMul_30)
  norm_num at h ⊢
  linarith

private lemma checkMul_31 : checkMulEntry Q_7 Q_24 Q_31 = true := by decide
private lemma frob_Estep_sub_Q31 : frob (Estep ^ 31 - matOfInt Q_31) ≤ (122 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 7) (b := 24) frob_Estep_sub_Q7 frob_Estep_sub_Q24 (frob_of_checkMulEntry checkMul_31)
  norm_num at h ⊢
  linarith

private lemma checkMul_32 : checkMulEntry Q_16 Q_16 Q_32 = true := by decide
private lemma frob_Estep_sub_Q32 : frob (Estep ^ 32 - matOfInt Q_32) ≤ (126 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 16) (b := 16) frob_Estep_sub_Q16 frob_Estep_sub_Q16 (frob_of_checkMulEntry checkMul_32)
  norm_num at h ⊢
  linarith

private lemma checkMul_34 : checkMulEntry Q_2 Q_32 Q_34 = true := by decide
private lemma frob_Estep_sub_Q34 : frob (Estep ^ 34 - matOfInt Q_34) ≤ (134 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 2) (b := 32) frob_Estep_sub_Q2 frob_Estep_sub_Q32 (frob_of_checkMulEntry checkMul_34)
  norm_num at h ⊢
  linarith

private lemma checkMul_37 : checkMulEntry Q_5 Q_32 Q_37 = true := by decide
private lemma frob_Estep_sub_Q37 : frob (Estep ^ 37 - matOfInt Q_37) ≤ (146 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 5) (b := 32) frob_Estep_sub_Q5 frob_Estep_sub_Q32 (frob_of_checkMulEntry checkMul_37)
  norm_num at h ⊢
  linarith

private lemma checkMul_42 : checkMulEntry Q_12 Q_30 Q_42 = true := by decide
private lemma frob_Estep_sub_Q42 : frob (Estep ^ 42 - matOfInt Q_42) ≤ (166 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 12) (b := 30) frob_Estep_sub_Q12 frob_Estep_sub_Q30 (frob_of_checkMulEntry checkMul_42)
  norm_num at h ⊢
  linarith

private lemma checkMul_48 : checkMulEntry Q_16 Q_32 Q_48 = true := by decide
private lemma frob_Estep_sub_Q48 : frob (Estep ^ 48 - matOfInt Q_48) ≤ (190 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 16) (b := 32) frob_Estep_sub_Q16 frob_Estep_sub_Q32 (frob_of_checkMulEntry checkMul_48)
  norm_num at h ⊢
  linarith

private lemma checkMul_53 : checkMulEntry Q_5 Q_48 Q_53 = true := by decide
private lemma frob_Estep_sub_Q53 : frob (Estep ^ 53 - matOfInt Q_53) ≤ (210 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 5) (b := 48) frob_Estep_sub_Q5 frob_Estep_sub_Q48 (frob_of_checkMulEntry checkMul_53)
  norm_num at h ⊢
  linarith

private lemma checkMul_55 : checkMulEntry Q_7 Q_48 Q_55 = true := by decide
private lemma frob_Estep_sub_Q55 : frob (Estep ^ 55 - matOfInt Q_55) ≤ (218 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 7) (b := 48) frob_Estep_sub_Q7 frob_Estep_sub_Q48 (frob_of_checkMulEntry checkMul_55)
  norm_num at h ⊢
  linarith

private lemma checkMul_58 : checkMulEntry Q_24 Q_34 Q_58 = true := by decide
private lemma frob_Estep_sub_Q58 : frob (Estep ^ 58 - matOfInt Q_58) ≤ (230 : ℝ) / 10000000 := by
  have h := frob_mul_approx (a := 24) (b := 34) frob_Estep_sub_Q24 frob_Estep_sub_Q34 (frob_of_checkMulEntry checkMul_58)
  norm_num at h ⊢
  linarith

private def targetExp : Fin 17 → ℕ := ![5, 6, 9, 12, 19, 23, 24, 27, 30, 31, 34, 37, 42, 48, 53, 55, 58]
private def coordPair : Fin 16 → Fin 8 × Fin 8 := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 3)]

private def Qtarget (j : Fin 17) : Fin 8 → Fin 8 → ℤ × ℤ :=
  match j.val with
  | 0 => Q_5
  | 1 => Q_6
  | 2 => Q_9
  | 3 => Q_12
  | 4 => Q_19
  | 5 => Q_23
  | 6 => Q_24
  | 7 => Q_27
  | 8 => Q_30
  | 9 => Q_31
  | 10 => Q_34
  | 11 => Q_37
  | 12 => Q_42
  | 13 => Q_48
  | 14 => Q_53
  | 15 => Q_55
  | _ => Q_58

private lemma frob_Estep_sub_Qtarget (j : Fin 17) :
    frob (Estep ^ (targetExp j) - matOfInt (Qtarget j)) ≤ (230 : ℝ) / 10000000 := by
  fin_cases j
  · exact le_trans frob_Estep_sub_Q5 (by norm_num)
  · exact le_trans frob_Estep_sub_Q6 (by norm_num)
  · exact le_trans frob_Estep_sub_Q9 (by norm_num)
  · exact le_trans frob_Estep_sub_Q12 (by norm_num)
  · exact le_trans frob_Estep_sub_Q19 (by norm_num)
  · exact le_trans frob_Estep_sub_Q23 (by norm_num)
  · exact le_trans frob_Estep_sub_Q24 (by norm_num)
  · exact le_trans frob_Estep_sub_Q27 (by norm_num)
  · exact le_trans frob_Estep_sub_Q30 (by norm_num)
  · exact le_trans frob_Estep_sub_Q31 (by norm_num)
  · exact le_trans frob_Estep_sub_Q34 (by norm_num)
  · exact le_trans frob_Estep_sub_Q37 (by norm_num)
  · exact le_trans frob_Estep_sub_Q42 (by norm_num)
  · exact le_trans frob_Estep_sub_Q48 (by norm_num)
  · exact le_trans frob_Estep_sub_Q53 (by norm_num)
  · exact le_trans frob_Estep_sub_Q55 (by norm_num)
  · exact le_trans frob_Estep_sub_Q58 (by norm_num)

private def B0Int (i j : Fin 17) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 1000000 | 1 => 1000000 | 2 => 1000000 | 3 => 1000000 | 4 => 1000000 | 5 => 1000000 | 6 => 1000000 | 7 => 1000000 | 8 => 1000000 | 9 => 1000000 | 10 => 1000000 | 11 => 1000000 | 12 => 1000000 | 13 => 1000000 | 14 => 1000000 | 15 => 1000000 | _ => 1000000
  | 1 => match j.val with | 0 => -107831 | 1 => -116494 | 2 => -122078 | 3 => -121888 | 4 => 521867 | 5 => -112975 | 6 => -93296 | 7 => -88592 | 8 => -84908 | 9 => -121583 | 10 => 91945 | 11 => 130897 | 12 => -96153 | 13 => -119471 | 14 => 110177 | 15 => 377081 | _ => 78985
  | 2 => match j.val with | 0 => -123612 | 1 => -98785 | 2 => -120675 | 3 => -124933 | 4 => -108968 | 5 => 276505 | 6 => 110166 | 7 => 45634 | 8 => -104863 | 9 => 34019 | 10 => -114272 | 11 => -107321 | 12 => 357855 | 13 => -31095 | 14 => 21511 | 15 => -123368 | _ => -48631
  | 3 => match j.val with | 0 => 66664 | 1 => -111835 | 2 => -109397 | 3 => -124666 | 4 => -5543 | 5 => -81010 | 6 => -31231 | 7 => -119719 | 8 => 75386 | 9 => -48684 | 10 => -117346 | 11 => 438677 | 12 => -122725 | 13 => 19808 | 14 => -63815 | 15 => -17421 | _ => 91376
  | 4 => match j.val with | 0 => 266860 | 1 => 102524 | 2 => -74888 | 3 => -50284 | 4 => -123914 | 5 => 92889 | 6 => -37390 | 7 => -104516 | 8 => -123505 | 9 => -121691 | 10 => 209144 | 11 => -123685 | 12 => -33085 | 13 => -113091 | 14 => 61347 | 15 => -104338 | _ => -34981
  | 5 => match j.val with | 0 => 147695 | 1 => 238493 | 2 => -116454 | 3 => -21592 | 4 => -94152 | 5 => 143347 | 6 => 286101 | 7 => -123831 | 8 => -39850 | 9 => 23144 | 10 => 53266 | 11 => -118018 | 12 => -71216 | 13 => -54635 | 14 => -112247 | 15 => -124920 | _ => -107636
  | 6 => match j.val with | 0 => -25849 | 1 => 118892 | 2 => -5651 | 3 => -103441 | 4 => 31914 | 5 => -124988 | 6 => -44666 | 7 => 219213 | 8 => -111699 | 9 => -101527 | 10 => -52592 | 11 => -123141 | 12 => -46590 | 13 => 301223 | 14 => -123824 | 15 => -22373 | _ => 79932
  | 7 => match j.val with | 0 => -103123 | 1 => -38058 | 2 => 2661 | 3 => 357174 | 4 => -124702 | 5 => -119384 | 6 => -124394 | 7 => 11839 | 8 => -53361 | 9 => 161334 | 10 => -23417 | 11 => -2426 | 12 => 110865 | 13 => -117850 | 14 => 204654 | 15 => -124993 | _ => 58341
  | 8 => match j.val with | 0 => 198563 | 1 => -82165 | 2 => -92969 | 3 => -119516 | 4 => 85364 | 5 => -114984 | 6 => 109520 | 7 => -55577 | 8 => 294740 | 9 => -12968 | 10 => 18101 | 11 => -65013 | 12 => -110081 | 13 => 81930 | 14 => -68549 | 15 => 19845 | _ => -124817
  | 9 => match j.val with | 0 => 221609 | 1 => 283198 | 2 => -41117 | 3 => -54680 | 4 => -99536 | 5 => -97158 | 6 => -89298 | 7 => 184358 | 8 => -92393 | 9 => 83209 | 10 => 100129 | 11 => -115649 | 12 => 28431 | 13 => -86068 | 14 => -122608 | 15 => -114319 | _ => -124439
  | 10 => match j.val with | 0 => -117875 | 1 => 113306 | 2 => -123946 | 3 => -9513 | 4 => 146714 | 5 => -29961 | 6 => -12806 | 7 => -123519 | 8 => -100714 | 9 => -113197 | 10 => -12957 | 11 => 571125 | 12 => -91065 | 13 => -111712 | 14 => -106930 | 15 => -11481 | _ => -13851
  | 11 => match j.val with | 0 => -28214 | 1 => -124716 | 2 => 199134 | 3 => -108994 | 4 => 6890 | 5 => 89617 | 6 => -124842 | 7 => 71760 | 8 => -101284 | 9 => -80590 | 10 => -29540 | 11 => -118698 | 12 => -124464 | 13 => 455620 | 14 => 92135 | 15 => -93809 | _ => -101694
  | 12 => match j.val with | 0 => 15095 | 1 => -30109 | 2 => 77265 | 3 => 13992 | 4 => -99915 | 5 => 71319 | 6 => 255127 | 7 => -12289 | 8 => -124417 | 9 => -102438 | 10 => -114289 | 11 => -53952 | 12 => -60613 | 13 => -92344 | 14 => 87727 | 15 => -124866 | _ => 188550
  | 13 => match j.val with | 0 => -122826 | 1 => 31766 | 2 => -117513 | 3 => 31517 | 4 => -44901 | 5 => 49677 | 6 => -100383 | 7 => -72426 | 8 => 1785 | 9 => -122482 | 10 => 515804 | 11 => -17102 | 12 => 357 | 13 => -89040 | 14 => -2132 | 15 => 13124 | _ => -111015
  | 14 => match j.val with | 0 => -50005 | 1 => -103961 | 2 => 278345 | 3 => -110993 | 4 => -69044 | 5 => -95972 | 6 => 98143 | 7 => -124070 | 8 => -37440 | 9 => 246500 | 10 => -82815 | 11 => -122129 | 12 => 326210 | 13 => 82521 | 14 => -118076 | 15 => -77909 | _ => 59051
  | 15 => match j.val with | 0 => -120967 | 1 => -87633 | 2 => -19489 | 3 => 708 | 4 => 129023 | 5 => -70552 | 6 => -28697 | 7 => 41788 | 8 => 54347 | 9 => 56869 | 10 => -124744 | 11 => 109484 | 12 => -34131 | 13 => -85069 | 14 => 377086 | 15 => -9705 | _ => -116014
  | _ => match j.val with | 0 => -87156 | 1 => -114783 | 2 => -51686 | 3 => -35739 | 4 => -34836 | 5 => -7350 | 6 => -107504 | 7 => 234049 | 8 => 264030 | 9 => 110146 | 10 => 107113 | 11 => -124532 | 12 => -107681 | 13 => -49821 | 14 => -74990 | 15 => 11180 | _ => 173597

private def RInt (i j : Fin 17) : ℤ :=
  match i.val with
  | 0 => match j.val with | 0 => 918 | 1 => 7406 | 2 => 4263 | 3 => 8895 | 4 => 2427 | 5 => -7602 | 6 => -13256 | 7 => 7645 | 8 => 12977 | 9 => 18261 | 10 => -5793 | 11 => 7889 | 12 => 8175 | 13 => -6345 | 14 => -6098 | 15 => -15041 | _ => -7168
  | 1 => match j.val with | 0 => 358 | 1 => -18853 | 2 => -14625 | 3 => -22454 | 4 => 37012 | 5 => 8445 | 6 => 30551 | 7 => -17156 | 8 => -16729 | 9 => -32265 | 10 => 16695 | 11 => -23850 | 12 => -29468 | 13 => -13790 | 14 => 9358 | 15 => 25769 | _ => 8061
  | 2 => match j.val with | 0 => 182 | 1 => -10432 | 2 => -13089 | 3 => -22182 | 4 => 5110 | 5 => -19193 | 6 => -12350 | 7 => -16182 | 8 => -762 | 9 => 402 | 10 => 14218 | 11 => 3257 | 12 => 8649 | 13 => -4264 | 14 => 9446 | 15 => 2045 | _ => 776
  | 3 => match j.val with | 0 => 378 | 1 => 2114 | 2 => 1800 | 3 => -11856 | 4 => -11770 | 5 => -4850 | 6 => -9987 | 7 => 22277 | 8 => 14538 | 9 => 2373 | 10 => 6727 | 11 => 6841 | 12 => 6370 | 13 => -2940 | 14 => -12462 | 15 => -21786 | _ => -7080
  | 4 => match j.val with | 0 => 497 | 1 => 10379 | 2 => 6514 | 3 => -40306 | 4 => 25739 | 5 => -4399 | 6 => 1096 | 7 => 13178 | 8 => 27575 | 9 => -8493 | 10 => 43805 | 11 => 11472 | 12 => -1990 | 13 => -21618 | 14 => 8558 | 15 => -5182 | _ => 18900
  | 5 => match j.val with | 0 => 571 | 1 => -1922 | 2 => 7410 | 3 => -12570 | 4 => 12885 | 5 => 4744 | 6 => -13014 | 7 => -5839 | 8 => -7870 | 9 => -10530 | 10 => 11684 | 11 => 9156 | 12 => -9787 | 13 => -13421 | 14 => -5919 | 15 => -6180 | _ => 12789
  | 6 => match j.val with | 0 => 699 | 1 => 8011 | 2 => 4224 | 3 => 17863 | 4 => -38132 | 5 => 10355 | 6 => -7260 | 7 => 2083 | 8 => 7395 | 9 => 20372 | 10 => -18005 | 11 => 3242 | 12 => 29238 | 13 => 19326 | 14 => -4195 | 15 => -4595 | _ => -15172
  | 7 => match j.val with | 0 => 746 | 1 => 5807 | 2 => 10572 | 3 => 8739 | 4 => -34342 | 5 => -12882 | 6 => -12261 | 7 => 1048 | 8 => 6005 | 9 => 37098 | 10 => -9398 | 11 => 10035 | 12 => 25589 | 13 => 10792 | 14 => -14789 | 15 => -8916 | _ => -3970
  | 8 => match j.val with | 0 => 314 | 1 => -22533 | 2 => -6743 | 3 => -28056 | 4 => 33301 | 5 => -11512 | 6 => 15178 | 7 => -13078 | 8 => 12438 | 9 => -34846 | 10 => 22837 | 11 => -18580 | 12 => -20366 | 13 => -12806 | 14 => 6436 | 15 => 16418 | _ => 15917
  | 9 => match j.val with | 0 => 441 | 1 => 17288 | 2 => 317 | 3 => 30222 | 4 => -24956 | 5 => 32650 | 6 => -15853 | 7 => 13190 | 8 => -17147 | 9 => 21670 | 10 => -21732 | 11 => 14879 | 12 => -5272 | 13 => 3448 | 14 => 5862 | 15 => -1049 | _ => 7281
  | 10 => match j.val with | 0 => 863 | 1 => 7801 | 2 => 598 | 3 => 10467 | 4 => -10405 | 5 => 3159 | 6 => -5670 | 7 => 5540 | 8 => 3040 | 9 => 14203 | 10 => -5512 | 11 => 8624 | 12 => 11663 | 13 => 21668 | 14 => 3174 | 15 => -5075 | _ => 444
  | 11 => match j.val with | 0 => 841 | 1 => -359 | 2 => 1929 | 3 => 17422 | 4 => -15065 | 5 => -3981 | 6 => -8582 | 7 => -875 | 8 => -2430 | 9 => 13270 | 10 => -574 | 11 => 4059 | 12 => 7218 | 13 => 8267 | 14 => -3331 | 15 => -1722 | _ => -7042
  | 12 => match j.val with | 0 => 780 | 1 => -7367 | 2 => 11239 | 3 => -13309 | 4 => 16485 | 5 => -18706 | 6 => 12312 | 7 => -388 | 8 => 10853 | 9 => -9916 | 10 => 10583 | 11 => -13651 | 12 => -7349 | 13 => -2148 | 14 => 7109 | 15 => 919 | _ => -6456
  | 13 => match j.val with | 0 => 813 | 1 => 323 | 2 => 938 | 3 => 13957 | 4 => -3660 | 5 => 11307 | 6 => 14875 | 7 => 6878 | 8 => -1220 | 9 => -8396 | 10 => -9655 | 11 => 6467 | 12 => -9594 | 13 => 4550 | 14 => -88 | 15 => -1068 | _ => -6032
  | 14 => match j.val with | 0 => 698 | 1 => -3771 | 2 => -4043 | 3 => 8445 | 4 => 13410 | 5 => 4062 | 6 => 11880 | 7 => -3948 | 8 => -10862 | 9 => -10858 | 10 => -11985 | 11 => -7238 | 12 => -4667 | 13 => 3562 | 14 => 1652 | 15 => 26355 | _ => -3196
  | 15 => match j.val with | 0 => 203 | 1 => 6697 | 2 => -7261 | 3 => 36933 | 4 => -39540 | 5 => 5200 | 6 => -9117 | 7 => -17546 | 8 => -29649 | 9 => 12837 | 10 => -52488 | 11 => -11767 | 12 => -2864 | 13 => 17127 | 14 => -15106 | 15 => -3864 | _ => -26915
  | _ => match j.val with | 0 => 699 | 1 => -590 | 2 => -4042 | 3 => -2211 | 4 => 31500 | 5 => 3202 | 6 => 21457 | 7 => 3172 | 8 => -8153 | 9 => -25182 | 10 => 8595 | 11 => -10833 | 12 => -5542 | 13 => -11408 | 14 => 10394 | 15 => 2972 | _ => 18863

private def checkB0Round : Bool :=
  (List.finRange 16).all fun i =>
    (List.finRange 17).all fun j =>
      let p := coordPair i
      let q := Qtarget j p.1 p.2
      let nsq := q.1 * q.1 + q.2 * q.2
      let diff := 8 * 1000000 * nsq - 1000000 * (Sscale * Sscale) - 8 * (Sscale * Sscale) * B0Int i.succ j
      decide (|diff| ≤ 8 * (Sscale * Sscale))

private lemma checkB0Round_true : checkB0Round = true := by decide

private def checkR_I_RB0 : Bool :=
  (List.finRange 17).all fun i =>
    let rowSum := (List.finRange 17).foldl (fun acc j =>
      let prod := (List.finRange 17).foldl (fun a k => a + RInt i k * B0Int k j) 0
      let tgt : ℤ := if i = j then 10000000000 else 0
      acc + |tgt - prod|) 0
    decide (rowSum ≤ 10000000)

private lemma checkR_I_RB0_true : checkR_I_RB0 = true := by decide

private def checkR_norm : Bool :=
  (List.finRange 17).all fun i =>
    let rowSum := (List.finRange 17).foldl (fun acc j => acc + |RInt i j|) 0
    decide (rowSum ≤ 330000)

private lemma checkR_norm_true : checkR_norm = true := by decide

private def checkR_col0 : Bool :=
  (List.finRange 17).all fun i =>
    decide (180 ≤ RInt i 0 ∧ RInt i 0 ≤ 1000)

private lemma checkR_col0_true : checkR_col0 = true := by decide

private noncomputable def Bmat : Matrix (Fin 17) (Fin 17) ℝ :=
  Matrix.of fun i j =>
    Fin.cases 1 (fun i' =>
      Complex.normSq ((Estep ^ (targetExp j)) (coordPair i').1 (coordPair i').2) - 1 / 8) i

private noncomputable def B0mat : Matrix (Fin 17) (Fin 17) ℝ :=
  Matrix.of fun i j => (B0Int i j : ℝ) / 1000000

private noncomputable def Rmat : Matrix (Fin 17) (Fin 17) ℝ :=
  Matrix.of fun i j => (RInt i j : ℝ) / 10000

private lemma normSq_sub_le (z w : ℂ) (hz : ‖z‖ ≤ 1) {e : ℝ} (he : ‖z - w‖ ≤ e) :
    |Complex.normSq z - Complex.normSq w| ≤ 2 * e + e ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
  have h2 : |‖z‖ - ‖w‖| ≤ e := h1.trans he
  have hw : ‖w‖ ≤ 1 + e := by
    have := abs_le.mp h2; linarith
  have hprod : |‖z‖ ^ 2 - ‖w‖ ^ 2| = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
    rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  rw [hprod]
  nlinarith [abs_nonneg (‖z‖ - ‖w‖), norm_nonneg z, norm_nonneg w]

private lemma Bmat_sub_B0mat (i j : Fin 17) : |Bmat i j - B0mat i j| ≤ 50 / 1000000 := by
  refine Fin.cases ?_ (fun i' => ?_) i
  · have h0 : B0Int 0 j = 1000000 := by fin_cases j <;> decide
    simp [Bmat, B0mat, h0]; norm_num
  · simp only [Bmat, B0mat, Matrix.of_apply, Fin.cases_succ]
    set u := (coordPair i').1
    set v := (coordPair i').2
    have herr : ‖(Estep ^ targetExp j) u v - (matOfInt (Qtarget j)) u v‖ ≤ (230 : ℝ) / 10000000 := by
      have h1 := norm_entry_le_frob (Estep ^ targetExp j - matOfInt (Qtarget j)) u v
      exact h1.trans (frob_Estep_sub_Qtarget j)
    have hns1 := normSq_sub_le ((Estep ^ targetExp j) u v) ((matOfInt (Qtarget j)) u v)
      (Estep_pow_entry_norm_le (targetExp j) u v) herr
    have hns2 : |Complex.normSq ((matOfInt (Qtarget j)) u v) - 1 / 8 - (B0Int i'.succ j : ℝ) / 1000000| ≤ 1 / 1000000 := by
      have hchk := checkB0Round_true
      dsimp [checkB0Round] at hchk
      rw [List.all_eq_true] at hchk
      have h1 := hchk i' (List.mem_finRange i')
      rw [List.all_eq_true] at h1
      have h2 := h1 j (List.mem_finRange j)
      rw [decide_eq_true_eq] at h2
      have hcast : |(8 * 1000000 * (((Qtarget j u v).1 : ℝ) ^ 2 + ((Qtarget j u v).2 : ℝ) ^ 2) -
          1000000 * ((Sscale : ℝ) ^ 2) - 8 * ((Sscale : ℝ) ^ 2) * (B0Int i'.succ j : ℝ))| ≤
          8 * ((Sscale : ℝ) ^ 2) := by
        have h2' : (|8 * 1000000 * ((Qtarget j u v).1 * (Qtarget j u v).1 + (Qtarget j u v).2 * (Qtarget j u v).2) -
            1000000 * (Sscale * Sscale) - 8 * (Sscale * Sscale) * B0Int i'.succ j| : ℝ) ≤
            ((8 * (Sscale * Sscale) : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h2'
        simpa [sq] using h2'
      have hq : Complex.normSq ((matOfInt (Qtarget j)) u v) =
          (((Qtarget j u v).1 : ℝ) ^ 2 + ((Qtarget j u v).2 : ℝ) ^ 2) / ((Sscale : ℝ) ^ 2) := by
        simp only [matOfInt, Matrix.of_apply, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      rw [hq]
      have hS : (0 : ℝ) < 8 * 1000000 * ((Sscale : ℝ) ^ 2) := by norm_num [Sscale]
      have hEq : (((Qtarget j u v).1 : ℝ) ^ 2 + ((Qtarget j u v).2 : ℝ) ^ 2) / ((Sscale : ℝ) ^ 2) - 1 / 8 - (B0Int i'.succ j : ℝ) / 1000000 =
          (8 * 1000000 * (((Qtarget j u v).1 : ℝ) ^ 2 + ((Qtarget j u v).2 : ℝ) ^ 2) -
            1000000 * ((Sscale : ℝ) ^ 2) - 8 * ((Sscale : ℝ) ^ 2) * (B0Int i'.succ j : ℝ)) / (8 * 1000000 * ((Sscale : ℝ) ^ 2)) := by
        have hS0 : (Sscale : ℝ) ≠ 0 := by norm_num [Sscale]
        field_simp [hS0]
      rw [hEq, abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have hmul : (1 : ℝ) / 1000000 * (8 * 1000000 * ((Sscale : ℝ) ^ 2)) = 8 * ((Sscale : ℝ) ^ 2) := by ring
      rw [hmul]
      exact hcast
    have htri := abs_add_le (Complex.normSq ((Estep ^ targetExp j) u v) - Complex.normSq ((matOfInt (Qtarget j)) u v))
      (Complex.normSq ((matOfInt (Qtarget j)) u v) - 1 / 8 - (B0Int i'.succ j : ℝ) / 1000000)
    have hEq : Complex.normSq ((Estep ^ targetExp j) u v) - 1 / 8 - (B0Int i'.succ j : ℝ) / 1000000 =
        (Complex.normSq ((Estep ^ targetExp j) u v) - Complex.normSq ((matOfInt (Qtarget j)) u v)) +
        (Complex.normSq ((matOfInt (Qtarget j)) u v) - 1 / 8 - (B0Int i'.succ j : ℝ) / 1000000) := by ring
    rw [hEq]
    norm_num at hns1 ⊢
    linarith

private lemma R_I_RB0_bound (i : Fin 17) :
    Finset.univ.sum (fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * B0mat) i j|) ≤ 1 / 1000 := by
  have hchk := checkR_I_RB0_true
  dsimp [checkR_I_RB0] at hchk
  rw [List.all_eq_true] at hchk
  have hi := hchk i (List.mem_finRange i)
  rw [decide_eq_true_eq] at hi
  rw [foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def] at hi
  have hinner : ∀ j : Fin 17, (List.finRange 17).foldl (fun a k => a + RInt i k * B0Int k j) 0 =
      Finset.univ.sum (fun k : Fin 17 => RInt i k * B0Int k j) := by
    intro j; rw [foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def]
  simp_rw [hinner] at hi
  have hcast : (Finset.univ.sum fun j : Fin 17 =>
      |((if i = j then (10000000000 : ℝ) else 0) - Finset.univ.sum (fun k : Fin 17 => (RInt i k : ℝ) * (B0Int k j : ℝ)))|) ≤ 10000000 := by
    have hi' : ((Finset.univ.sum fun j : Fin 17 =>
        |(if i = j then (10000000000 : ℤ) else 0) - Finset.univ.sum (fun k : Fin 17 => RInt i k * B0Int k j)| : ℤ) : ℝ) ≤ 10000000 := by
      exact_mod_cast hi
    push_cast at hi'
    refine le_trans ?_ hi'
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs <;> simp
  have hEq : (Finset.univ.sum fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * B0mat) i j|) =
      (Finset.univ.sum fun j : Fin 17 =>
        |((if i = j then (10000000000 : ℝ) else 0) - Finset.univ.sum (fun k : Fin 17 => (RInt i k : ℝ) * (B0Int k j : ℝ)))|) / 10000000000 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Rmat, B0mat, Matrix.of_apply]
    rw [show (10000000000 : ℝ) = |10000000000| by norm_num, ← abs_div]
    congr 1
    rw [sub_div, Finset.sum_div]
    congr 1
    · split_ifs <;> norm_num
    · refine Finset.sum_congr rfl fun k _ => by ring
  rw [hEq]
  linarith

private lemma R_row_sum_bound (i : Fin 17) :
    Finset.univ.sum (fun j : Fin 17 => |Rmat i j|) ≤ 33 := by
  have hchk := checkR_norm_true
  dsimp [checkR_norm] at hchk
  rw [List.all_eq_true] at hchk
  have hi := hchk i (List.mem_finRange i)
  rw [decide_eq_true_eq, foldl_add_eq_sum, zero_add, ← Fin.sum_univ_def] at hi
  have hcast : (Finset.univ.sum fun j : Fin 17 => |(RInt i j : ℝ)|) ≤ 330000 := by
    have hi' : ((Finset.univ.sum fun j : Fin 17 => |RInt i j| : ℤ) : ℝ) ≤ 330000 := by exact_mod_cast hi
    simpa using hi'
  have hEq : (Finset.univ.sum fun j : Fin 17 => |Rmat i j|) =
      (Finset.univ.sum fun j : Fin 17 => |(RInt i j : ℝ)|) / 10000 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Rmat, abs_div]
  rw [hEq]
  linarith

private lemma R_col0_bounds (i : Fin 17) : 18 / 1000 ≤ Rmat i 0 ∧ Rmat i 0 ≤ 1 / 10 := by
  have hchk := checkR_col0_true
  dsimp [checkR_col0] at hchk
  rw [List.all_eq_true] at hchk
  have hi := hchk i (List.mem_finRange i)
  rw [decide_eq_true_eq] at hi
  have h1 : (180 : ℝ) ≤ (RInt i 0 : ℝ) := by exact_mod_cast hi.1
  have h2 : (RInt i 0 : ℝ) ≤ 1000 := by exact_mod_cast hi.2
  simp only [Rmat, Matrix.of_apply]
  constructor <;> linarith

private lemma I_sub_RB_row_sum (i : Fin 17) :
    Finset.univ.sum (fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat) i j|) ≤ 1 / 30 := by
  have hsplit : (1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat =
      ((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * B0mat) + Rmat * (B0mat - Bmat) := by
    rw [Matrix.mul_sub]; abel
  rw [hsplit]
  have h1 : Finset.univ.sum (fun j : Fin 17 =>
      |(((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * B0mat) + Rmat * (B0mat - Bmat)) i j|) ≤
      Finset.univ.sum (fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * B0mat) i j|) +
      Finset.univ.sum (fun j : Fin 17 => |(Rmat * (B0mat - Bmat)) i j|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_add_le _ _
  have h2 : Finset.univ.sum (fun j : Fin 17 => |(Rmat * (B0mat - Bmat)) i j|) ≤ 17 * (33 * (50 / 1000000)) := by
    have hterm : ∀ j : Fin 17, |(Rmat * (B0mat - Bmat)) i j| ≤ 33 * (50 / 1000000) := by
      intro j
      rw [Matrix.mul_apply]
      calc |Finset.univ.sum fun k : Fin 17 => Rmat i k * (B0mat - Bmat) k j|
          ≤ Finset.univ.sum fun k : Fin 17 => |Rmat i k * (B0mat - Bmat) k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ Finset.univ.sum fun k : Fin 17 => |Rmat i k| * (50 / 1000000) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, Matrix.sub_apply, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (Bmat_sub_B0mat k j) (abs_nonneg _)
        _ = (Finset.univ.sum fun k : Fin 17 => |Rmat i k|) * (50 / 1000000) := (Finset.sum_mul _ _ _).symm
        _ ≤ 33 * (50 / 1000000) := mul_le_mul_of_nonneg_right (R_row_sum_bound i) (by norm_num)
    calc Finset.univ.sum (fun j : Fin 17 => |(Rmat * (B0mat - Bmat)) i j|)
        ≤ Finset.univ.sum (fun _ : Fin 17 => (33 : ℝ) * (50 / 1000000)) := Finset.sum_le_sum fun j _ => hterm j
      _ = 17 * (33 * (50 / 1000000)) := by simp
  have h3 := R_I_RB0_bound i
  linarith

private lemma exists_pos_weights :
    ∃ w : Fin 17 → ℝ, (∀ j, 0 < w j) ∧ Bmat.mulVec w = fun i => if i = 0 then 1 else 0 := by
  have hcontr : ∀ (v : Fin 17 → ℝ) (M : ℝ), (∀ j, |v j| ≤ M) →
      ∀ i, |(((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat).mulVec v) i| ≤ (1 / 30) * M := by
    intro v M hM i
    rw [Matrix.mulVec, dotProduct]
    calc |Finset.univ.sum fun j : Fin 17 => ((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat) i j * v j|
        ≤ Finset.univ.sum fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat) i j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.univ.sum fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat) i j| * M := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
      _ = (Finset.univ.sum fun j : Fin 17 => |((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat) i j|) * M :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 30) * M := mul_le_mul_of_nonneg_right (I_sub_RB_row_sum i) (le_trans (abs_nonneg (v 0)) (hM 0))
  have hinj : Function.Injective Bmat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 17)) (fun i => |v i|) (by simp)
    have hvEq : ((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat).mulVec v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
    have hle := hcontr v |v i0| (fun j => hi0 j (Finset.mem_univ j)) i0
    rw [hvEq] at hle
    have hv0 : |v i0| = 0 := by linarith [abs_nonneg (v i0)]
    funext j
    have hj : |v j| ≤ 0 := by linarith [hi0 j (Finset.mem_univ j)]
    exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  have hsurj : Function.Surjective Bmat.mulVecLin :=
    LinearMap.surjective_of_injective hinj
  obtain ⟨w, hw⟩ := hsurj (fun i => if i = 0 then 1 else 0)
  rw [Matrix.mulVecLin_apply] at hw
  refine ⟨w, ?_, hw⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 17)) (fun i => |w i|) (by simp)
  have hdiff : ∀ i : Fin 17, w i - Rmat i 0 = (((1 : Matrix (Fin 17) (Fin 17) ℝ) - Rmat * Bmat).mulVec w) i := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hw]
    simp [Matrix.mulVec, dotProduct]
  have hbound : ∀ i : Fin 17, |w i - Rmat i 0| ≤ (1 / 30) * |w i0| := by
    intro i
    rw [hdiff i]
    exact hcontr w |w i0| (fun j => hi0 j (Finset.mem_univ j)) i
  have hwi0 : |w i0| ≤ 1 / 9 := by
    have h1 := hbound i0
    have h2 := (R_col0_bounds i0).2
    have h3 := (R_col0_bounds i0).1
    have h4 : |w i0| - |Rmat i0 0| ≤ |w i0 - Rmat i0 0| := abs_sub_abs_le_abs_sub _ _
    have hrnn : 0 ≤ Rmat i0 0 := by linarith
    rw [abs_of_nonneg hrnn] at h4
    linarith
  intro j
  have h1 := (abs_le.mp (hbound j)).1
  have h2 := (R_col0_bounds j).1
  linarith

private lemma feasible_exists :
    ∃ (support : Finset ℝ) (weight : ℝ → ℝ),
      support.Nonempty ∧
      (∀ t ∈ support, 0 < weight t) ∧
      (support.sum weight = 1) ∧
      ∀ u v : Fin 8,
        (support.sum fun t => weight t *
          Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • adjP8) u v)) = 1 / 8 := by
  obtain ⟨w, hw_pos, hw_eq⟩ := exists_pos_weights
  let f : Fin 17 → ℝ := fun j => (targetExp j : ℝ) * (1 / 2 : ℝ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hnat : targetExp a = targetExp b := by
      have : (targetExp a : ℝ) = (targetExp b : ℝ) := by dsimp [f] at hab; linarith
      exact_mod_cast this
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hnat; decide)
  let support : Finset ℝ := Finset.univ.image f
  let weight : ℝ → ℝ := fun t => if h : ∃ j : Fin 17, f j = t then w h.choose else 0
  have hweight_f : ∀ j : Fin 17, weight (f j) = w j := by
    intro j
    have hex : ∃ k : Fin 17, f k = f j := ⟨j, rfl⟩
    dsimp [weight]
    rw [dite_eq_left hex]
    exact congrArg w (hf_inj hex.choose_spec)
  have hsum_w : Finset.univ.sum w = 1 := by
    have h0 := congrFun hw_eq 0
    simpa [Matrix.mulVec, dotProduct, Bmat] using h0
  have hcoord : ∀ i' : Fin 16,
      Finset.univ.sum (fun j : Fin 17 => w j * Complex.normSq ((Estep ^ targetExp j) (coordPair i').1 (coordPair i').2)) = 1 / 8 := by
    intro i'
    have hi := congrFun hw_eq i'.succ
    simp only [Matrix.mulVec, dotProduct, Bmat, Matrix.of_apply, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte] at hi
    have hsplit : Finset.univ.sum (fun j : Fin 17 =>
        (Complex.normSq ((Estep ^ targetExp j) (coordPair i').1 (coordPair i').2) - 1 / 8) * w j) =
        (Finset.univ.sum fun j : Fin 17 => w j * Complex.normSq ((Estep ^ targetExp j) (coordPair i').1 (coordPair i').2)) -
        (1 / 8) * Finset.univ.sum w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hsum_w, mul_one] at hi
    linarith
  let avg (u v : Fin 8) : ℝ := Finset.univ.sum fun j : Fin 17 => w j * Complex.normSq ((Estep ^ targetExp j) u v)
  have havg_sym : ∀ u v : Fin 8, avg u v = avg v u := by
    intro u v; dsimp [avg]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ht := congrFun (congrFun (Estep_pow_transpose (targetExp j)) u) v
    simp only [Matrix.transpose_apply] at ht
    rw [ht]
  have havg_centro : ∀ u v : Fin 8, avg (revFin8 u) (revFin8 v) = avg u v := by
    intro u v; dsimp [avg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Estep_pow_centrosym]
  have havg_row : ∀ u : Fin 8, Finset.univ.sum (fun v : Fin 8 => avg u v) = 1 := by
    intro u; dsimp [avg]
    rw [Finset.sum_comm]
    have h1 : (Finset.univ.sum fun j : Fin 17 => Finset.univ.sum fun v : Fin 8 => w j * Complex.normSq ((Estep ^ targetExp j) u v)) =
        Finset.univ.sum fun j : Fin 17 => w j * (Finset.univ.sum fun v : Fin 8 => Complex.normSq ((Estep ^ targetExp j) u v)) := by
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    simp_rw [Estep_pow_row_sum, mul_one, hsum_w]
  have hcanon : ∀ u v : Fin 8, u.val ≤ v.val → u.val + v.val < 7 → avg u v = 1 / 8 := by
    intro u v huv hlt
    have hex : ∃ i' : Fin 16, coordPair i' = (u, v) := by
      revert u v huv hlt; decide
    obtain ⟨i', hi'⟩ := hex
    have h1 := hcoord i'
    rw [hi'] at h1
    exact h1
  have havg_nonanti : ∀ u v : Fin 8, u.val + v.val ≠ 7 → avg u v = 1 / 8 := by
    intro u v huv
    have hu := u.isLt; have hv := v.isLt
    by_cases hlt : u.val + v.val < 7
    · by_cases hle : u.val ≤ v.val
      · exact hcanon u v hle hlt
      · rw [havg_sym]; exact hcanon v u (by omega) (by omega)
    · rw [← havg_centro]
      by_cases hle : (revFin8 u).val ≤ (revFin8 v).val
      · exact hcanon (revFin8 u) (revFin8 v) hle (by dsimp [revFin8]; omega)
      · rw [havg_sym]; exact hcanon (revFin8 v) (revFin8 u) (by omega) (by dsimp [revFin8]; omega)
  have havg_all : ∀ u v : Fin 8, avg u v = 1 / 8 := by
    intro u v
    by_cases huv : u.val + v.val = 7
    · have hv : v = revFin8 u := by ext; dsimp [revFin8]; omega
      subst hv
      have hr := havg_row u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (revFin8 u))] at hr
      have hrest : (Finset.univ.erase (revFin8 u)).sum (fun k : Fin 8 => avg u k) = 7 * (1 / 8 : ℝ) := by
        have h1 : (Finset.univ.erase (revFin8 u)).sum (fun k : Fin 8 => avg u k) =
            (Finset.univ.erase (revFin8 u)).sum (fun _ : Fin 8 => (1 / 8 : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk => havg_nonanti u k ?_
          have hne : k ≠ revFin8 u := (Finset.mem_erase.mp hk).1
          intro heq; apply hne; ext; dsimp [revFin8]; omega
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    · exact havg_nonanti u v huv
  refine ⟨support, weight, ?_, ?_, ?_, ?_⟩
  · exact ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hweight_f j]
    exact hw_pos j
  · dsimp only [support]
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    rw [Finset.sum_congr rfl fun j _ => hweight_f j]
    exact hsum_w
  · intro u v
    dsimp only [support]
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hwf : ∀ j : Fin 17, weight (f j) * Complex.normSq (NormedSpace.exp (((f j : ℂ) * Complex.I) • adjP8) u v) =
        w j * Complex.normSq (NormedSpace.exp (((f j : ℂ) * Complex.I) • adjP8) u v) := fun j => by rw [hweight_f j]
    simp_rw [hwf]
    have hEq : (Finset.univ.sum fun j : Fin 17 =>
        w j * Complex.normSq (NormedSpace.exp (((f j : ℂ) * Complex.I) • adjP8) u v)) = avg u v := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [exp_nat_mul_Xstep]
    rw [hEq]
    exact havg_all u v

theorem wishpool_solution : wishpool_target_prop := by
  classical
  obtain ⟨s0, w0, hne0, hpos0, hsum0, hmix0⟩ := feasible_exists
  have hex : ∃ n : ℕ, ∃ (support : Finset ℝ) (weight : ℝ → ℝ),
      (support.Nonempty ∧ (∀ t ∈ support, 0 < weight t) ∧ (support.sum weight = 1) ∧
        ∀ u v : Fin 8, (support.sum fun t => weight t *
          Complex.normSq (NormedSpace.exp (((t : ℂ) * Complex.I) • adjP8) u v)) = 1 / 8) ∧
      support.card = n := ⟨s0.card, s0, w0, ⟨hne0, hpos0, hsum0, hmix0⟩, rfl⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · exact Nat.find_spec hex
  · intro support weight hfeas
    exact Nat.find_min' hex ⟨support, weight, hfeas, rfl⟩
