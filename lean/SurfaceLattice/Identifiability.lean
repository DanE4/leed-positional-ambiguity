import Mathlib

/-!
# Aperture reduction (H0) and the covering lemma (H1)

* H0: a pattern that is periodic under the substrate reciprocal lattice Λ (an exact LEED pattern:
  a union of cosets of Λ) is determined by its part inside any ball whose radius is at least a
  covering radius of Λ. With the covering radii of the square (b/√2) and hexagonal (b/√3)
  lattices, the aperture is irrelevant for exact (ε = 0) ambiguity once it reaches that radius.
* H1: a cyclic subgroup that is a union of subgroups is one of them. H1b is the converse
  (Cohn 1994, Math. Scand. 75, p. 44): a non-cyclic group is the union of its proper subgroups.
-/

namespace SurfaceLattice

/-- H0: for Λ-periodic sets, agreement inside a ball of radius R ≥ ρ (ρ a covering radius of Λ)
is the same as equality. -/
theorem visible_eq_iff_eq {E : Type*} [SeminormedAddCommGroup E] (Λ : AddSubgroup E)
    {ρ R : ℝ} (hcov : ∀ x : E, ∃ l ∈ Λ, ‖x - l‖ ≤ ρ) (hR : ρ ≤ R)
    {P Q : Set E} (hP : ∀ x ∈ P, ∀ l ∈ Λ, x + l ∈ P) (hQ : ∀ x ∈ Q, ∀ l ∈ Λ, x + l ∈ Q) :
    P ∩ Metric.closedBall 0 R = Q ∩ Metric.closedBall 0 R ↔ P = Q := by
  have key : ∀ {P Q : Set E}, (∀ x ∈ P, ∀ l ∈ Λ, x + l ∈ P) → (∀ x ∈ Q, ∀ l ∈ Λ, x + l ∈ Q) →
      P ∩ Metric.closedBall 0 R = Q ∩ Metric.closedBall 0 R → P ⊆ Q := by
    intro P Q hP hQ h x hx
    obtain ⟨l, hl, hxl⟩ := hcov x
    have h1 : x + -l ∈ P := hP x hx (-l) (Λ.neg_mem hl)
    have h2 : x + -l ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right, ← sub_eq_add_neg]; linarith
    have h3 : x + -l ∈ Q ∩ Metric.closedBall 0 R := by rw [← h]; exact ⟨h1, h2⟩
    simpa using hQ _ h3.1 l hl
  exact ⟨fun h => Set.Subset.antisymm (key hP hQ h) (key hQ hP h.symm), fun h => h ▸ rfl⟩

/-- H0b: the square lattice of spacing b has covering radius at most b/√2. -/
theorem square_covering {b : ℝ} (hb : 0 < b) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ m n : ℤ, ‖x - !₂[m * b, n * b]‖ ≤ b / Real.sqrt 2 := by
  have row : ∀ t : ℝ, (t - round (t / b) * b) ^ 2 ≤ b ^ 2 / 4 := by
    intro t
    obtain ⟨h1, h2⟩ := abs_le.mp (abs_sub_round (t / b))
    have : t - round (t / b) * b = b * (t / b - round (t / b)) := by field_simp
    rw [this, mul_pow]
    nlinarith [sq_nonneg b, mul_nonneg (by linarith : (0:ℝ) ≤ 1/2 - (t / b - round (t / b)))
      (by linarith : (0:ℝ) ≤ 1/2 + (t / b - round (t / b)))]
  refine ⟨round (x 0 / b), round (x 1 / b), ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  have := row (x.ofLp 0); have := row (x.ofLp 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  linarith

/-- H0c: the hexagonal lattice b₁ = b(1,0), b₂ = b(1/2, √3/2) has covering radius at most b/√3.
Proof: round to the nearest row n₀, then within the row; if that point is too far, the next row
(shifted by b/2) is close enough. Tight at the deep hole (b/2, b/(2√3)). -/
theorem hex_covering {b : ℝ} (hb : 0 < b) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ m n : ℤ, ‖x - !₂[(m + n / 2) * b, n * (Real.sqrt 3 / 2) * b]‖ ≤ b / Real.sqrt 3 := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < Real.sqrt 3 := by positivity
  set h := Real.sqrt 3 / 2 * b with hh
  have hpos : 0 < h := by positivity
  set t := x.ofLp 1 / h
  set n₀ := ⌊t⌋
  set f := t - n₀
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  set m₀ := round (x.ofLp 0 / b - n₀ / 2)
  set e := x.ofLp 0 / b - n₀ / 2 - m₀
  have he12 : -(1 / 2) ≤ e ∧ e ≤ 1 / 2 := abs_le.mp (abs_sub_round _)
  obtain ⟨he1, he2⟩ := he12
  have hx0 : x.ofLp 0 = (m₀ + n₀ / 2 + e) * b := by simp only [e]; field_simp; ring
  have hx1 : x.ofLp 1 = (n₀ + f) * h := by simp only [f, t]; field_simp; ring
  -- a candidate whose horizontal/vertical errors are u*b and v*h is within b/√3
  have key : ∀ (m n : ℤ) (u v : ℝ), x.ofLp 0 - (m + n / 2) * b = u * b →
      x.ofLp 1 - n * (Real.sqrt 3 / 2) * b = v * h → u ^ 2 + 3 / 4 * v ^ 2 ≤ 1 / 3 →
      ‖x - !₂[(m + n / 2) * b, n * (Real.sqrt 3 / 2) * b]‖ ≤ b / Real.sqrt 3 := by
    intro m n u v hu hv huv
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_le_left (by positivity), div_pow, s3, hu, hv, hh]
    have : (u * b) ^ 2 + (v * (Real.sqrt 3 / 2 * b)) ^ 2 = b ^ 2 * (u ^ 2 + 3 / 4 * v ^ 2) := by
      ring_nf; rw [s3]; ring
    rw [this]; nlinarith [sq_nonneg b]
  -- the inequality behind the hexagonal covering radius (tight at d = 1/2, g = 1/3)
  have ineq : ∀ d g : ℝ, 0 ≤ d → d ≤ 1 / 2 → 0 ≤ g → d + 3 / 2 * g ≤ 1 →
      d ^ 2 + 3 / 4 * g ^ 2 ≤ 1 / 3 := by
    intro d g hd hd' hg hdg
    nlinarith [mul_nonneg hg (by linarith : (0:ℝ) ≤ 2 * (1 - d) / 3 - g),
      mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (1 - d) / 3 - g) (by linarith : (0:ℝ) ≤ 1 - d),
      mul_nonneg hd (by linarith : (0:ℝ) ≤ 1 / 2 - d)]
  have hv₀ : x.ofLp 1 - (n₀ : ℝ) * (Real.sqrt 3 / 2) * b = f * h := by rw [hx1, hh]; ring
  have hv₁ : x.ofLp 1 - ((n₀ + 1 : ℤ) : ℝ) * (Real.sqrt 3 / 2) * b = (f - 1) * h := by
    push_cast; rw [hx1, hh]; ring
  rcases le_or_gt 0 e with he | he
  · by_cases hA : e + 3 / 2 * f ≤ 1
    · exact ⟨m₀, n₀, key m₀ n₀ e f (by rw [hx0]; ring) hv₀ (ineq e f he he2 hf0 hA)⟩
    · refine ⟨m₀, n₀ + 1, key m₀ (n₀ + 1) (e - 1 / 2) (f - 1) (by push_cast; rw [hx0]; ring) hv₁ ?_⟩
      nlinarith [ineq (1 / 2 - e) (1 - f) (by linarith) (by linarith) (by linarith) (by linarith)]
  · by_cases hA : -e + 3 / 2 * f ≤ 1
    · refine ⟨m₀, n₀, key m₀ n₀ e f (by rw [hx0]; ring) hv₀ ?_⟩
      nlinarith [ineq (-e) f (by linarith) (by linarith) hf0 hA]
    · refine ⟨m₀ - 1, n₀ + 1,
        key (m₀ - 1) (n₀ + 1) (e + 1 / 2) (f - 1) (by push_cast; rw [hx0]; ring) hv₁ ?_⟩
      nlinarith [ineq (1 / 2 + e) (1 - f) (by linarith) (by linarith) (by linarith) (by linarith)]

/-- H1: if a family of additive subgroups has union equal (as a set) to a cyclic subgroup C,
then C is a member of the family. -/
theorem mem_of_iUnion_eq_cyclic {A : Type*} [AddGroup A] (C : AddSubgroup A) [IsAddCyclic C]
    (S : Set (AddSubgroup A)) (hS : ⋃ H ∈ S, (H : Set A) = C) : ∃ H ∈ S, H = C := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := C)
  have hmem : (g : A) ∈ ⋃ H ∈ S, (H : Set A) := by rw [hS]; exact g.2
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
  obtain ⟨H, hHS, hgH⟩ := hmem
  refine ⟨H, hHS, le_antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
  · have : y ∈ ⋃ H ∈ S, (H : Set A) := Set.mem_biUnion hHS hy
    rw [hS] at this; exact this
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨y, hy⟩)
    have hy' : y = k • (g : A) := by
      have := congrArg Subtype.val hk; simpa using this.symm
    rw [hy']; exact H.zsmul_mem hgH k

/-- H1b (Cohn's converse): a non-cyclic group is the union of its proper subgroups. -/
theorem iUnion_proper_of_not_cyclic {A : Type*} [AddGroup A] (h : ¬ IsAddCyclic A) :
    ⋃ H ∈ {H : AddSubgroup A | H ≠ ⊤}, (H : Set A) = Set.univ := by
  ext a
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  refine ⟨AddSubgroup.zmultiples a, fun htop => h ⟨a, fun x => ?_⟩, AddSubgroup.mem_zmultiples a⟩
  show x ∈ AddSubgroup.zmultiples a
  rw [htop]; exact AddSubgroup.mem_top x

end SurfaceLattice
