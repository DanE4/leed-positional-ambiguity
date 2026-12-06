import Mathlib

/-!
# The mimic theorem

Main result: `mimic_iff`. Helper lemmas are `private`: `pins.toml` pins the definitions,
`mimic_of_pair`, `order_three_of_mimic` and `mimic_iff`; the kernel check of that theorem covers
everything it uses. Everything is in the substrate basis.
-/

namespace SurfaceLattice

open Matrix

/-- A superlattice: an additive subgroup of the substrate lattice ℤ² (substrate basis). -/
abbrev Sublattice := AddSubgroup (Fin 2 → ℤ)

/-- Spot positions of `S` in substrate reciprocal units: all k ∈ ℚ² with k·s ∈ ℤ for every s ∈ S
(the dual lattice; the 2π of the convention is divided out). -/
def spots (S : Sublattice) : Set (Fin 2 → ℚ) :=
  {k | ∀ s ∈ S, ∃ n : ℤ, k ⬝ᵥ (fun i => (s i : ℚ)) = n}

/-- The domain of `S` produced by the point-group element `g`. -/
def domain (g : GL (Fin 2) ℤ) (S : Sublattice) : Sublattice :=
  S.map (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℤ)).toAddMonoidHom

/-- The overlay: spot positions of all `G`-domains of `S` together. -/
def overlay (G : Subgroup (GL (Fin 2) ℤ)) (S : Sublattice) : Set (Fin 2 → ℚ) :=
  ⋃ g ∈ G, spots (domain g S)

/-- The doubled cell 2L. -/
def doubled (L : Sublattice) : Sublattice := L.map (nsmulAddMonoidHom 2)

/-- `S` is the doubled cell of `L` and `S'` an index-2 sublattice of `L`, up to `G`. -/
def IsMimicPair (G : Subgroup (GL (Fin 2) ℤ)) (L S S' : Sublattice) : Prop :=
  (∃ g ∈ G, S = domain g (doubled L)) ∧
    ∃ g ∈ G, ∃ S₀ : Sublattice, S₀ ≤ L ∧ S₀.relIndex L = 2 ∧ S' = domain g S₀

private theorem mem_domain {g : GL (Fin 2) ℤ} {S : Sublattice} {x : Fin 2 → ℤ} :
    x ∈ domain g S ↔ ∃ s ∈ S, (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s = x := by
  simp [domain, AddSubgroup.mem_map]

private theorem mem_doubled {L : Sublattice} {x : Fin 2 → ℤ} : x ∈ doubled L ↔ ∃ l ∈ L, 2 • l = x := by
  simp [doubled, AddSubgroup.mem_map]

private theorem domain_one (S : Sublattice) : domain 1 S = S := by
  ext x; simp [mem_domain]

private theorem domain_mul (g h : GL (Fin 2) ℤ) (S : Sublattice) :
    domain (g * h) S = domain g (domain h S) := by
  ext x
  simp only [mem_domain]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, by rw [Matrix.mulVec_mulVec, Units.val_mul]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [Matrix.mulVec_mulVec, Units.val_mul]⟩

private theorem domain_mono (g : GL (Fin 2) ℤ) {S T : Sublattice} (h : S ≤ T) : domain g S ≤ domain g T :=
  AddSubgroup.map_mono h

private theorem domain_doubled (g : GL (Fin 2) ℤ) (L : Sublattice) :
    domain g (doubled L) = doubled (domain g L) := by
  ext x
  simp only [mem_domain, mem_doubled]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by rw [Matrix.mulVec_smul]⟩

private theorem overlay_domain (G : Subgroup (GL (Fin 2) ℤ)) {h : GL (Fin 2) ℤ} (hh : h ∈ G)
    (S : Sublattice) : overlay G (domain h S) = overlay G S := by
  ext k
  simp only [overlay, Set.mem_iUnion]
  constructor
  · rintro ⟨g, hg, hk⟩
    exact ⟨g * h, G.mul_mem hg hh, by rwa [domain_mul]⟩
  · rintro ⟨g, hg, hk⟩
    refine ⟨g * h⁻¹, G.mul_mem hg (G.inv_mem hh), ?_⟩
    rwa [← domain_mul, inv_mul_cancel_right]

/-- An integer 2×2 matrix of order 3 satisfies 1 + A + A² = 0. -/
private theorem rot3_matrix (A : Matrix (Fin 2) (Fin 2) ℤ) (h3 : A * A * A = 1) (h1 : A ≠ 1) :
    1 + A + A * A = 0 := by
  have hdet : A.det = 1 := by
    have h := congrArg Matrix.det h3
    simp only [Matrix.det_mul, Matrix.det_one] at h
    have hu : IsUnit A.det := IsUnit.of_mul_eq_one (A.det * A.det) (by linarith)
    rcases Int.isUnit_iff.mp hu with h' | h'
    · exact h'
    · rw [h'] at h; norm_num at h
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun h3 0) 0
  have e01 := congrFun (congrFun h3 0) 1
  have e10 := congrFun (congrFun h3 1) 0
  have e11 := congrFun (congrFun h3 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true] at e00 e01 e10 e11
  by_cases ht : A 0 0 + A 1 1 = -1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        Matrix.one_apply_ne, Matrix.zero_apply, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
        not_false_eq_true, Fin.zero_eta, Fin.mk_one]
    · linear_combination A 0 0 * ht - hdet
    · linear_combination A 0 1 * ht
    · linear_combination A 1 0 * ht
    · linear_combination A 1 1 * ht - hdet
  · exfalso
    have ht' : A 0 0 + A 1 1 + 1 ≠ 0 := fun h => ht (by linarith)
    have ha : (A 0 0 + A 1 1 - 1) * A 0 0 = 1 := by
      apply mul_left_cancel₀ ht'; linear_combination e00 + (A 0 0 + (A 0 0 + A 1 1)) * hdet
    have hd : (A 0 0 + A 1 1 - 1) * A 1 1 = 1 := by
      apply mul_left_cancel₀ ht'; linear_combination e11 + (A 1 1 + (A 0 0 + A 1 1)) * hdet
    have hb : (A 0 0 + A 1 1 - 1) * A 0 1 = 0 := by
      apply mul_left_cancel₀ ht'; linear_combination e01 + A 0 1 * hdet
    have hc : (A 0 0 + A 1 1 - 1) * A 1 0 = 0 := by
      apply mul_left_cancel₀ ht'; linear_combination e10 + A 1 0 * hdet
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact ha)) with h | h
    · rw [h] at ha hd hb hc
      have hd1 : A 1 1 = 1 := by linarith
      rw [hd1] at hb hc
      apply h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rw [h] at ha hd
      have hd1 : A 1 1 = 1 := by linarith
      rw [hd1] at hd; norm_num at hd

private theorem rot3_vec (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (v : Fin 2 → ℤ) :
    v + (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v
      + (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = 0 := by
  have hp : ρ ^ 3 = 1 := h3 ▸ pow_orderOf_eq_one ρ
  have hA : (ρ : Matrix (Fin 2) (Fin 2) ℤ) * ρ * ρ = 1 := by
    have := congrArg Units.val hp
    simpa [pow_succ] using this
  have h1 : (ρ : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 := by
    intro h
    have : ρ = 1 := Units.ext h
    rw [this, orderOf_one] at h3
    norm_num at h3
  have key : (1 + (ρ : Matrix (Fin 2) (Fin 2) ℤ) + (ρ : Matrix (Fin 2) (Fin 2) ℤ) * (ρ : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ v = 0 := by
    rw [rot3_matrix _ hA h1, Matrix.zero_mulVec]
  rwa [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at key

/-- The character of an index-2 subgroup. -/
private theorem exists_char {A : Type*} [AddCommGroup A] (T : AddSubgroup A) (h : T.index = 2) :
    ∃ χ : A →+ ZMod 2, χ ≠ 0 ∧ ∀ t, χ t = 0 ↔ t ∈ T := by
  classical
  obtain ⟨a, ha⟩ := AddSubgroup.index_eq_two_iff.mp h
  have ha0 : a ∉ T := by
    have := ha 0; simpa [Xor, T.zero_mem] using this
  have haa : a + a ∈ T := by
    have := ha a; simpa [Xor, ha0] using this
  have key : ∀ x, x ∉ T → x + a ∈ T := fun x hx => by
    have := ha x; simpa [Xor, hx] using this
  refine ⟨AddMonoidHom.mk' (fun x => if x ∈ T then 0 else 1) ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · simp [hx, hy, T.add_mem hx hy]
    · have : x + y ∉ T := fun h => hy (by simpa using T.add_mem (T.neg_mem hx) h)
      simp [hx, hy, this]
    · have : x + y ∉ T := fun h => hx (by simpa using T.add_mem h (T.neg_mem hy))
      simp [hx, hy, this]
    · have : x + y ∈ T := by
        have h1 := T.add_mem (key x hx) (key y hy)
        have h2 := T.sub_mem h1 haa
        have e : x + a + (y + a) - (a + a) = x + y := by abel
        rwa [e] at h2
      simp only [hx, hy, this, ite_true, ite_false]
      decide
  · intro h0
    have := DFunLike.congr_fun h0 a
    simp [ha0] at this
  · intro t
    by_cases ht : t ∈ T <;> simp [ht]

/-- A free ℤ-module of rank ≤ 2 has at most three nonzero homomorphisms to ℤ/2. -/
private theorem hom_count {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (hr : Module.finrank ℤ M ≤ 2) (c p0 p1 p2 : M →+ ZMod 2) (hc : c ≠ 0)
    (h0 : p0 ≠ 0 ∧ p0 ≠ c) (h1 : p1 ≠ 0 ∧ p1 ≠ c) (h2 : p2 ≠ 0 ∧ p2 ≠ c)
    (hs : p0 + p1 + p2 = 0) : False := by
  classical
  let b := Module.finBasis ℤ M
  let e : (M →+ ZMod 2) → (Fin (Module.finrank ℤ M) → ZMod 2) := fun p i => p (b i)
  have he : Function.Injective e := by
    intro p q hpq
    have : p.toIntLinearMap = q.toIntLinearMap := b.ext fun i => congrFun hpq i
    ext x
    exact LinearMap.congr_fun this x
  have hcard : Fintype.card (Fin (Module.finrank ℤ M) → ZMod 2) ≤ 4 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc 2 ^ Module.finrank ℤ M ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hr
      _ = 4 := by norm_num
  have h2x : ∀ p : M →+ ZMod 2, p + p = 0 := by
    intro p; ext x; exact CharTwo.add_self_eq_zero (p x)
  have h01 : p0 ≠ p1 := by
    rintro rfl; rw [h2x, zero_add] at hs; exact h2.1 hs
  have h02 : p0 ≠ p2 := by
    rintro rfl
    have : p1 = 0 := by
      have e' : p0 + p1 + p0 = p1 + (p0 + p0) := by abel
      rwa [e', h2x, add_zero] at hs
    exact h1.1 this
  have h12 : p1 ≠ p2 := by
    rintro rfl
    rw [add_assoc, h2x, add_zero] at hs; exact h0.1 hs
  let s : Finset (M →+ ZMod 2) := {0, c, p0, p1, p2}
  have hs5 : s.card = 5 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp [Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, h0.1.symm, h1.1.symm,
        h2.1.symm, hc.symm, h0.2.symm, h1.2.symm, h2.2.symm]
  have := Finset.card_le_univ (s.image e)
  rw [Finset.card_image_of_injective s he, hs5] at this
  omega

/-- The rotation ρ restricted to a ρ-invariant sublattice. -/
private def rotL (ρ : GL (Fin 2) ℤ) (L : Sublattice) (hL : domain ρ L = L) : ↥L →+ ↥L :=
  AddMonoidHom.mk'
    (fun l => ⟨(ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ l.1, by
      have : (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ l.1 ∈ domain ρ L := mem_domain.mpr ⟨l.1, l.2, rfl⟩
      rwa [hL] at this⟩)
    (by intro a b; ext1; simp [Matrix.mulVec_add])

private theorem rotL_sum (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (L : Sublattice) (hL : domain ρ L = L)
    (l : ↥L) : l + rotL ρ L hL l + rotL ρ L hL (rotL ρ L hL l) = 0 :=
  Subtype.ext (rot3_vec ρ h3 l.1)

private theorem finrank_sublattice_le (L : Sublattice) :
    Module.finrank ℤ ↥(AddSubgroup.toIntSubmodule L) ≤ 2 := by
  have := Submodule.finrank_le (AddSubgroup.toIntSubmodule L)
  simpa using this

/-- Core of the sufficiency direction: every spot of the doubled cell 2L is a spot of one of the
three rotational domains of an index-2 sublattice S₀ of L. -/
private theorem spots_doubled_subset (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (L S₀ : Sublattice)
    (hL : domain ρ L = L) (hle : S₀ ≤ L) (hidx : S₀.relIndex L = 2) :
    spots (doubled L) ⊆ spots S₀ ∪ spots (domain ρ S₀) ∪ spots (domain ρ (domain ρ S₀)) := by
  intro k hk
  obtain ⟨χ, hχ0, hχ⟩ := exists_char (S₀.addSubgroupOf L) hidx
  have hn : ∀ l : ↥L, ∃ n : ℤ, 2 * (k ⬝ᵥ fun i => ((l.1 i : ℤ) : ℚ)) = n := by
    intro l
    obtain ⟨n, hn⟩ := hk (2 • l.1) (mem_doubled.mpr ⟨l.1, l.2, rfl⟩)
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  choose n hn using hn
  have nadd : ∀ a b, n (a + b) = n a + n b := by
    intro a b
    have : ((n (a + b) : ℤ) : ℚ) = ((n a + n b : ℤ) : ℚ) := by
      push_cast
      rw [← hn, ← hn, ← hn]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    exact_mod_cast this
  let φ : ↥L →+ ZMod 2 := AddMonoidHom.mk' (fun l => (n l : ZMod 2)) (by intro a b; simp [nadd])
  -- φ l = 0 means k · l is an integer
  have hint : ∀ l : ↥L, φ l = 0 → ∃ m : ℤ, (k ⬝ᵥ fun i => ((l.1 i : ℤ) : ℚ)) = m := by
    intro l hl
    have hl' : ((n l : ℤ) : ZMod 2) = 0 := hl
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n l) 2).mp hl'
    refine ⟨m, ?_⟩
    have h2 := hn l
    rw [hm] at h2
    push_cast at h2
    linarith
  set r := rotL ρ L hL with hr
  have hsum : φ + φ.comp r + φ.comp (r.comp r) = 0 := by
    ext l
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    rw [← map_add, ← map_add, rotL_sum ρ h3 L hL l, map_zero]
  have hχS : ∀ t : ↥L, t.1 ∈ S₀ → χ t = 0 := fun t ht =>
    (hχ t).mpr (AddSubgroup.mem_addSubgroupOf.mpr ht)
  have main : (φ = 0 ∨ φ = χ) ∨ (φ.comp r = 0 ∨ φ.comp r = χ) ∨
      (φ.comp (r.comp r) = 0 ∨ φ.comp (r.comp r) = χ) := by
    by_contra hcon
    simp only [not_or] at hcon
    have : Module.Free ℤ ↥L := inferInstanceAs (Module.Free ℤ ↥(AddSubgroup.toIntSubmodule L))
    have : Module.Finite ℤ ↥L := inferInstanceAs (Module.Finite ℤ ↥(AddSubgroup.toIntSubmodule L))
    exact hom_count (finrank_sublattice_le L) χ φ (φ.comp r) (φ.comp (r.comp r)) hχ0
      ⟨hcon.1.1, hcon.1.2⟩ ⟨hcon.2.1.1, hcon.2.1.2⟩ ⟨hcon.2.2.1, hcon.2.2.2⟩ hsum
  have vanish : ∀ ψ : ↥L →+ ZMod 2, (ψ = 0 ∨ ψ = χ) → ∀ t : ↥L, t.1 ∈ S₀ → ψ t = 0 := by
    rintro ψ (rfl | rfl) t ht
    · rfl
    · exact hχS t ht
  rcases main with h | h | h
  · left; left
    intro s hs
    exact hint ⟨s, hle hs⟩ (vanish _ h ⟨s, hle hs⟩ hs)
  · left; right
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_domain.mp hs
    exact hint (r ⟨t, hle ht⟩) (vanish _ h ⟨t, hle ht⟩ ht)
  · right
    intro s hs
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := mem_domain.mp hs
    exact hint (r (r ⟨t, hle ht⟩)) (vanish _ h ⟨t, hle ht⟩ ht)

private theorem spots_anti {S T : Sublattice} (h : S ≤ T) : spots T ⊆ spots S :=
  fun _ hk s hs => hk s (h hs)

/-- Spots of a domain: k is a spot of gS iff gᵀk is a spot of S. -/
private theorem spots_domain (g : GL (Fin 2) ℤ) (S : Sublattice) (k : Fin 2 → ℚ) :
    k ∈ spots (domain g S) ↔
      (k ᵥ* ((g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ))) ∈ spots S := by
  constructor
  · intro h s hs
    obtain ⟨n, hn⟩ := h _ (mem_domain.mpr ⟨s, hs, rfl⟩)
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [dotProduct, vecMul, mulVec, Fin.sum_univ_two]
    ring
  · intro h s hs
    obtain ⟨t, ht, rfl⟩ := mem_domain.mp hs
    obtain ⟨n, hn⟩ := h t ht
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [dotProduct, vecMul, mulVec, Fin.sum_univ_two]
    ring

private theorem doubled_le_of_index_two {L S₀ : Sublattice} (hidx : S₀.relIndex L = 2) :
    doubled L ≤ S₀ := by
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_doubled.mp hx
  obtain ⟨χ, -, hχ⟩ := exists_char (S₀.addSubgroupOf L) hidx
  have h0 : χ (2 • (⟨l, hl⟩ : ↥L)) = 0 := by
    rw [map_nsmul, two_nsmul]; exact CharTwo.add_self_eq_zero _
  exact AddSubgroup.mem_addSubgroupOf.mp ((hχ _).mp h0)

private theorem overlay_pair (G : Subgroup (GL (Fin 2) ℤ)) (ρ : GL (Fin 2) ℤ) (hρ : ρ ∈ G)
    (h3 : orderOf ρ = 3) (L S₀ : Sublattice) (hL : domain ρ L = L) (hle : S₀ ≤ L)
    (hidx : S₀.relIndex L = 2) : overlay G (doubled L) = overlay G S₀ := by
  ext k
  simp only [overlay, Set.mem_iUnion]
  constructor
  · rintro ⟨g, hg, hk⟩
    have hk' := spots_doubled_subset ρ h3 L S₀ hL hle hidx ((spots_domain g _ k).mp hk)
    rcases hk' with (hk' | hk') | hk'
    · exact ⟨g, hg, (spots_domain g _ k).mpr hk'⟩
    · refine ⟨g * ρ, G.mul_mem hg hρ, ?_⟩
      rw [domain_mul]; exact (spots_domain g _ k).mpr hk'
    · refine ⟨g * ρ * ρ, G.mul_mem (G.mul_mem hg hρ) hρ, ?_⟩
      rw [mul_assoc, domain_mul, domain_mul]; exact (spots_domain g _ k).mpr hk'
  · rintro ⟨g, hg, hk⟩
    exact ⟨g, hg, spots_anti (domain_mono g (doubled_le_of_index_two hidx)) hk⟩

private theorem mulVec_inj (g : GL (Fin 2) ℤ) {x y : Fin 2 → ℤ}
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x = (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ y) : x = y := by
  have e : ∀ v : Fin 2 → ℤ, ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← e x, h, e y]

/-- An index-2 sublattice of a ρ-invariant lattice is never ρ-invariant. -/
private theorem not_invariant (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (L S₀ : Sublattice)
    (hL : domain ρ L = L) (hidx : S₀.relIndex L = 2) : domain ρ S₀ ≠ S₀ := by
  intro hinv
  obtain ⟨χ, hχ0, hχ⟩ := exists_char (S₀.addSubgroupOf L) hidx
  set r := rotL ρ L hL with hr
  have hmem : ∀ l : ↥L, (r l).1 ∈ S₀ ↔ l.1 ∈ S₀ := by
    intro l
    constructor
    · intro h
      rw [← hinv] at h
      obtain ⟨t, ht, hte⟩ := mem_domain.mp h
      have : t = l.1 := mulVec_inj ρ hte
      rwa [← this]
    · intro h
      have : (r l).1 ∈ domain ρ S₀ := mem_domain.mpr ⟨l.1, h, rfl⟩
      rwa [hinv] at this
  have hrl : ∀ l : ↥L, χ (r l) = χ l := by
    intro l
    have hiff : χ (r l) = 0 ↔ χ l = 0 := by
      rw [hχ, hχ, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]; exact hmem l
    have : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact this _ _ hiff
  apply hχ0
  ext l
  have h := congrArg χ (rotL_sum ρ h3 L hL l)
  rw [map_add, map_add, map_zero, ← hr, hrl (r l), hrl] at h
  have : ∀ a : ZMod 2, a + a + a = 0 → a = 0 := by decide
  exact this _ h

private theorem le_of_doubled_le {L L' : Sublattice} (h : doubled L ≤ doubled L') : L ≤ L' := by
  intro l hl
  obtain ⟨l', hl', he⟩ := mem_doubled.mp (h (mem_doubled.mpr ⟨l, hl, rfl⟩))
  have : l' = l := by
    funext i
    have := congrFun he i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
    omega
  rwa [← this]

private theorem domain_eq_of_le (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] {g : GL (Fin 2) ℤ} (hg : g ∈ G)
    {L : Sublattice} (h : L ≤ domain g L) : domain g L = L := by
  obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg⟩ : G))
  have hgm : g ^ m = 1 := by simpa using congrArg Subtype.val hm
  have mono : ∀ i : ℕ, domain g L ≤ domain (g ^ (i + 1)) L := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', domain_mul]
      exact (domain_mono g h).trans (domain_mono g ih)
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have := mono i
  rw [hgm, domain_one] at this
  exact le_antisymm this h

private theorem not_equiv_pair (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (h3 : orderOf ρ = 3) (L S₀ : Sublattice) (hL : domain ρ L = L)
    (hidx : S₀.relIndex L = 2) {g : GL (Fin 2) ℤ} (hg : g ∈ G) : domain g (doubled L) ≠ S₀ := by
  intro h
  rw [domain_doubled] at h
  have h1 : doubled L ≤ doubled (domain g L) := h ▸ doubled_le_of_index_two hidx
  have h2 : domain g L = L := domain_eq_of_le G hg (le_of_doubled_le h1)
  rw [h2] at h
  apply not_invariant ρ h3 L S₀ hL hidx
  rw [← h, domain_doubled, hL]

private theorem mimic_of_isMimicPair (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) (L S S' : Sublattice) (hL : domain ρ L = L)
    (h : IsMimicPair G L S S') :
    overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S' := by
  obtain ⟨⟨g1, hg1, rfl⟩, g2, hg2, S₀, hle, hidx, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · rw [overlay_domain G hg1, overlay_domain G hg2]
    exact overlay_pair G ρ hρ h3 L S₀ hL hle hidx
  · rintro ⟨g, hg, h⟩
    have h' := congrArg (domain g2⁻¹) h
    rw [← domain_mul, ← domain_mul, ← domain_mul, inv_mul_cancel, domain_one] at h'
    exact not_equiv_pair G ρ h3 L S₀ hL hidx
      (G.mul_mem (G.mul_mem (G.inv_mem hg2) hg) hg1) h'

/-- H2, sufficiency (the ⇐ direction of `mimic_iff`): a doubled cell 2L and an index-2 sublattice
of L, for L invariant under a 3-fold rotation of G, have the same overlay and are not
G-equivalent. -/
theorem mimic_of_pair (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (h : ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice, domain ρ L = L ∧
      (IsMimicPair G L S S' ∨ IsMimicPair G L S' S)) :
    overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S' := by
  obtain ⟨ρ, hρ, h3, L, hL, h | h⟩ := h
  · exact mimic_of_isMimicPair G ρ hρ h3 L S S' hL h
  · obtain ⟨ho, hne⟩ := mimic_of_isMimicPair G ρ hρ h3 L S' S hL h
    refine ⟨ho.symm, ?_⟩
    rintro ⟨g, hg, rfl⟩
    exact hne ⟨g⁻¹, G.inv_mem hg, by rw [← domain_mul, inv_mul_cancel, domain_one]⟩

/-! ## Necessity, first half: a mimic pair forces a 3-fold rotation

Covering dichotomy (a lattice with no common prime factor has a faithful functional), a
G-invariant quadratic form with at most three pairs of minimal vectors, reduction by the common
factor, and the mod-2 argument. -/

/-! ### Covering dichotomy -/

/-- If no prime divides a, b and d together (a ≠ 0), some b + t d is coprime to a. -/
private theorem exists_coprime_shift (a b d : ℤ) (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ d)) :
    ∃ t : ℤ, IsCoprime a (b + t * d) := by
  classical
  let P : Finset ℕ := a.natAbs.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ b))
  let t : ℕ := ∏ q ∈ P, q
  refine ⟨(t : ℤ), ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_of_dvd
  intro p hp hpa hpx
  have hpa' : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
  have hpx' : (p : ℤ) ∣ b + (t : ℤ) * d := Int.natCast_dvd.mpr hpx
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hb : (p : ℤ) ∣ b
  · have hd : ¬ (p : ℤ) ∣ d := fun hd => h p hp ⟨hpa', hb, hd⟩
    have ht : ¬ (p : ℤ) ∣ (t : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro hdiv
      obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).exists_mem_finset_dvd hdiv
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
      subst this
      exact (Finset.mem_filter.mp hq).2 hb
    have : (p : ℤ) ∣ (t : ℤ) * d := (dvd_add_right hb).mp hpx'
    rcases hpp.dvd_or_dvd this with h1 | h1
    · exact ht h1
    · exact hd h1
  · have hmem : p ∈ P :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, by simpa using ha⟩, hb⟩
    have hdiv : (p : ℤ) ∣ (t : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q => q) hmem)
    exact hb ((dvd_add_left (Dvd.dvd.mul_right hdiv d)).mp hpx')

/-- A subgroup of ℤ has a generator. -/
private theorem int_subgroup_gen (H : AddSubgroup ℤ) : ∃ a ∈ H, ∀ x ∈ H, a ∣ x := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  refine ⟨g.1, g.2, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
  have : j * g.1 = x := by simpa using congrArg Subtype.val hj
  exact Dvd.intro_left j this

/-- "S ⊆ pℤ²". -/
private def InMul (p : ℕ) (S : Sublattice) : Prop := ∀ v ∈ S, (p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1

/-- A finite-index lattice contained in no pℤ² has a faithful functional: k·v ∈ ℤ ⇔ v ∈ S. -/
private theorem exists_faithful (S : Sublattice) [hS : S.FiniteIndex]
    (hp : ∀ p : ℕ, p.Prime → ¬ InMul p S) :
    ∃ (c₀ : Fin 2 → ℤ) (n : ℤ), n ≠ 0 ∧ IsCoprime (c₀ 0) (c₀ 1) ∧
      ∀ v : Fin 2 → ℤ, n ∣ c₀ ⬝ᵥ v ↔ v ∈ S := by
  have hN : S.index ≠ 0 := hS.index_ne_zero
  have hNmem : ∀ v : Fin 2 → ℤ, S.index • v ∈ S := fun v => S.nsmul_index_mem v
  -- generator a of the first-coordinate projection, with a witness w
  obtain ⟨a, haP, ha⟩ := int_subgroup_gen (S.map (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0))
  obtain ⟨w, hw, hwa⟩ := AddSubgroup.mem_map.mp haP
  have hwa' : w 0 = a := hwa
  have ha' : ∀ v ∈ S, a ∣ v 0 := fun v hv => ha _ (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩)
  have ha0 : a ≠ 0 := by
    intro h0
    have := ha' _ (hNmem (Pi.single 0 1))
    rw [h0, zero_dvd_iff] at this
    simp at this
    exact hN this
  -- generator d of the vectors (0, y) in S
  obtain ⟨d, hdK, hd⟩ := int_subgroup_gen (S.comap (AddMonoidHom.single (fun _ : Fin 2 => ℤ) 1))
  have hdS : (Pi.single 1 d : Fin 2 → ℤ) ∈ S := hdK
  have hd' : ∀ y : ℤ, (Pi.single 1 y : Fin 2 → ℤ) ∈ S → d ∣ y := fun y hy => hd y hy
  -- no prime divides a, w 1 and d
  have hgcd : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ w 1 ∧ (p : ℤ) ∣ d) := by
    rintro p hpp ⟨h1, h2, h3⟩
    apply hp p hpp
    intro v hv
    obtain ⟨j, hj⟩ := ha' v hv
    have hmem : v - j • w ∈ S := S.sub_mem hv (S.zsmul_mem hw j)
    have heq : v - j • w = Pi.single 1 (v 1 - j * w 1) := by
      funext i
      fin_cases i
      · simp [hwa', hj, mul_comm]
      · simp
    rw [heq] at hmem
    have h4 : (p : ℤ) ∣ v 1 - j * w 1 := h3.trans (hd' _ hmem)
    refine ⟨hj ▸ Dvd.dvd.mul_right h1 j, ?_⟩
    have := dvd_add h4 (Dvd.dvd.mul_left h2 j)
    simpa using this
  obtain ⟨t, ht⟩ := exists_coprime_shift a (w 1) d ha0 hgcd
  -- the primitive vector u = w + t (0, d)
  set u : Fin 2 → ℤ := w + t • Pi.single 1 d with hu
  have huS : u ∈ S := S.add_mem hw (S.zsmul_mem hdS t)
  have hu0 : u 0 = a := by simp [hu, hwa']
  have hu1 : u 1 = w 1 + t * d := by simp [hu]
  have hcop : IsCoprime (u 0) (u 1) := by rw [hu0, hu1]; exact ht
  -- generator n of { det(u, v) : v ∈ S }
  let D : (Fin 2 → ℤ) →+ ℤ := AddMonoidHom.mk' (fun v => u 0 * v 1 - u 1 * v 0)
    (by intro x y; simp only [Pi.add_apply]; ring)
  obtain ⟨n, hnI, hn⟩ := int_subgroup_gen (S.map D)
  obtain ⟨s₀, hs₀, hs₀n⟩ := AddSubgroup.mem_map.mp hnI
  have hs₀n' : u 0 * s₀ 1 - u 1 * s₀ 0 = n := hs₀n
  have hn' : ∀ v ∈ S, n ∣ u 0 * v 1 - u 1 * v 0 :=
    fun v hv => hn _ (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩)
  have hn0 : n ≠ 0 := by
    intro h0
    have := hn' _ (hNmem (Pi.single 1 1))
    rw [h0, zero_dvd_iff] at this
    simp at this
    rcases this with h | h
    · exact ha0 (hu0 ▸ h)
    · exact hN h
  refine ⟨![-u 1, u 0], n, hn0, ?_, fun v => ?_⟩
  · simpa using hcop.symm.neg_left
  have hk : (![-u 1, u 0] : Fin 2 → ℤ) ⬝ᵥ v = u 0 * v 1 - u 1 * v 0 := by
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [hk]
  constructor
  · rintro ⟨m, hdet⟩
    -- x = v - m s₀ has det(u, x) = 0, so it is a multiple of u
    set x : Fin 2 → ℤ := v - m • s₀ with hx
    have hx0 : u 0 * x 1 = u 1 * x 0 := by
      simp only [hx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hdet - m * hs₀n'
    have hdvd : u 0 ∣ x 0 := hcop.dvd_of_dvd_mul_left ⟨x 1, hx0.symm⟩
    obtain ⟨j, hj⟩ := hdvd
    have hu0' : u 0 ≠ 0 := hu0 ▸ ha0
    have hx1 : x 1 = u 1 * j := by
      apply mul_left_cancel₀ hu0'
      rw [hx0, hj]; ring
    have hxu : x = j • u := by
      funext i
      fin_cases i
      · simp [hj, mul_comm]
      · simp [hx1, mul_comm]
    have : v = x + m • s₀ := by simp [hx]
    rw [this, hxu]
    exact S.add_mem (S.zsmul_mem huS j) (S.zsmul_mem hs₀ m)
  · intro hv
    exact hn' v hv

/-- (c/n)·v is an integer iff n divides c·v. -/
private theorem div_dot_iff (c v : Fin 2 → ℤ) {n : ℤ} (hn : n ≠ 0) :
    (∃ m : ℤ, (fun i => (c i : ℚ) / n) ⬝ᵥ (fun i => (v i : ℚ)) = m) ↔ n ∣ c ⬝ᵥ v := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e : ((fun i => (c i : ℚ) / n) ⬝ᵥ fun i => (v i : ℚ)) = ((c ⬝ᵥ v : ℤ) : ℚ) / n := by
    simp [dotProduct, Fin.sum_univ_two]
    field_simp
  rw [e]
  constructor
  · rintro ⟨m, hm⟩
    rw [div_eq_iff hq] at hm
    refine ⟨m, ?_⟩
    have : ((c ⬝ᵥ v : ℤ) : ℚ) = ((n * m : ℤ) : ℚ) := by rw [hm]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; push_cast; field_simp⟩

/-- Covering dichotomy: if the spots of S are covered by the spots of a family of lattices, one
of them lies inside S, or S ⊆ pℤ² for a prime p. -/
private theorem cover_dichotomy (S : Sublattice) [S.FiniteIndex] (𝒯 : Set Sublattice)
    (hcov : spots S ⊆ ⋃ T ∈ 𝒯, spots T) :
    (∃ T ∈ 𝒯, T ≤ S) ∨ ∃ p : ℕ, p.Prime ∧ InMul p S := by
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨c₀, n, hn0, -, hk⟩ := exists_faithful S hcon.2
  have hkS : (fun i => (c₀ i : ℚ) / n) ∈ spots S :=
    fun s hs => (div_dot_iff c₀ s hn0).mpr ((hk s).mpr hs)
  obtain ⟨T, hT, hkT⟩ : ∃ T ∈ 𝒯, (fun i => (c₀ i : ℚ) / n) ∈ spots T := by
    simpa only [Set.mem_iUnion, exists_prop] using hcov hkS
  exact hcon.1 T hT fun v hv => (hk v).mp ((div_dot_iff c₀ v hn0).mp (hkT v hv))

/-! ### Invariant quadratic form and minimal vectors -/

/-- The integer binary quadratic form a v₀² + 2b v₀v₁ + c v₁². -/
private def qf (a b c : ℤ) (v : Fin 2 → ℤ) : ℤ := a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2

/-- Its bilinear form. -/
private def bf (a b c : ℤ) (u v : Fin 2 → ℤ) : ℤ :=
  a * u 0 * v 0 + b * (u 0 * v 1 + u 1 * v 0) + c * u 1 * v 1

private theorem qf_comb (a b c α β : ℤ) (x y : Fin 2 → ℤ) :
    qf a b c (α • x + β • y)
      = α ^ 2 * qf a b c x + 2 * α * β * bf a b c x y + β ^ 2 * qf a b c y := by
  simp [qf, bf]; ring

private theorem qf_smul (a b c D : ℤ) (v : Fin 2 → ℤ) : qf a b c (D • v) = D ^ 2 * qf a b c v := by
  simp [qf]; ring

private theorem balanced (α D : ℤ) (hD : D ≠ 0) : ∃ a₀ r : ℤ, α = D * a₀ + r ∧ 4 * r ^ 2 ≤ D ^ 2 := by
  refine ⟨round ((α : ℚ) / D), α - D * round ((α : ℚ) / D), by ring, ?_⟩
  have h := abs_le.mp (abs_sub_round ((α : ℚ) / D))
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have key : (4 * ((α : ℚ) - D * round ((α : ℚ) / D)) ^ 2) ≤ (D : ℚ) ^ 2 := by
    have e : ((α : ℚ) - D * round ((α : ℚ) / D)) = D * ((α : ℚ) / D - round ((α : ℚ) / D)) := by
      field_simp
    rw [e, mul_pow]
    have h2 : ((α : ℚ) / D - round ((α : ℚ) / D)) ^ 2 ≤ (1 / 2) ^ 2 :=
      sq_le_sq' (by linarith [h.1]) h.2
    nlinarith [sq_nonneg (D : ℚ)]
  exact_mod_cast key

private theorem bf_bound {a b c m : ℤ} (hmin : ∀ v : Fin 2 → ℤ, v ≠ 0 → m ≤ qf a b c v)
    {x y : Fin 2 → ℤ} (hx : qf a b c x = m) (hy : qf a b c y = m)
    (h1 : x ≠ y) (h2 : x ≠ -y) : -m ≤ 2 * bf a b c x y ∧ 2 * bf a b c x y ≤ m := by
  have hp : x + y ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
  have hq : x - y ≠ 0 := sub_ne_zero.mpr h1
  have e1 := hmin _ hp
  have e2 := hmin _ hq
  have f1 : qf a b c (x + y) = qf a b c x + 2 * bf a b c x y + qf a b c y := by
    simp [qf, bf]; ring
  have f2 : qf a b c (x - y) = qf a b c x - 2 * bf a b c x y + qf a b c y := by
    simp [qf, bf]; ring
  constructor <;> linarith

/-- Two minimal vectors that are not ± each other span ℤ². -/
private theorem decomp {a b c m : ℤ} (hm : 0 < m)
    (hmin : ∀ v : Fin 2 → ℤ, v ≠ 0 → m ≤ qf a b c v) {x y : Fin 2 → ℤ} (hx : qf a b c x = m) (hy : qf a b c y = m)
    (h1 : x ≠ y) (h2 : x ≠ -y) (z : Fin 2 → ℤ) : ∃ a₀ b₀ : ℤ, z = a₀ • x + b₀ • y := by
  obtain ⟨hB1, hB2⟩ := bf_bound hmin hx hy h1 h2
  have hlag : (a * c - b * b) * (x 0 * y 1 - x 1 * y 0) ^ 2
      = qf a b c x * qf a b c y - bf a b c x y ^ 2 := by
    simp [qf, bf]; ring
  have hD : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    intro h0
    rw [h0, hx, hy] at hlag
    nlinarith
  obtain ⟨a₀, α', hα, hα'⟩ := balanced (z 0 * y 1 - z 1 * y 0) _ hD
  obtain ⟨b₀, β', hβ, hβ'⟩ := balanced (x 0 * z 1 - x 1 * z 0) _ hD
  refine ⟨a₀, b₀, ?_⟩
  by_contra hne
  have hv0 : z - (a₀ • x + b₀ • y) ≠ 0 := sub_ne_zero.mpr hne
  have hDv : (x 0 * y 1 - x 1 * y 0) • (z - (a₀ • x + b₀ • y)) = α' • x + β' • y := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      linear_combination x 0 * hα + y 0 * hβ
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      linear_combination x 1 * hα + y 1 * hβ
  have hqv := congrArg (qf a b c) hDv
  rw [qf_smul, qf_comb, hx, hy] at hqv
  have hmv := hmin _ hv0
  set D := x 0 * y 1 - x 1 * y 0 with hDdef
  set B := bf a b c x y with hBdef
  have k1 : |2 * α'| ≤ |D| := sq_le_sq.mp (by nlinarith)
  have k2 : |2 * β'| ≤ |D| := sq_le_sq.mp (by nlinarith)
  have k3 : |2 * B| ≤ m := abs_le.mpr ⟨hB1, hB2⟩
  have k4 : (2 * α') * (2 * β') * (2 * B) ≤ |D| * |D| * m :=
    calc (2 * α') * (2 * β') * (2 * B) ≤ |(2 * α') * (2 * β') * (2 * B)| := le_abs_self _
      _ = |2 * α'| * |2 * β'| * |2 * B| := by rw [abs_mul, abs_mul]
      _ ≤ |D| * |D| * m := by gcongr
  have k5 : |D| * |D| = D ^ 2 := by rw [abs_mul_abs_self]; ring
  rw [k5] at k4
  have hD2 : 0 < D ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmv hD2.le, mul_le_mul_of_nonneg_right hα' hm.le,
    mul_le_mul_of_nonneg_right hβ' hm.le, mul_pos hD2 hm]

/-- A third minimal vector is ±x ± y, and the product of the signs is fixed by the form. -/
private theorem third_minimal {a b c m : ℤ} (hm : 0 < m)
    (hmin : ∀ v : Fin 2 → ℤ, v ≠ 0 → m ≤ qf a b c v) {x y z : Fin 2 → ℤ} (hx : qf a b c x = m) (hy : qf a b c y = m)
    (h1 : x ≠ y) (h2 : x ≠ -y) (hz : qf a b c z = m)
    (hzx1 : z ≠ x) (hzx2 : z ≠ -x) (hzy1 : z ≠ y) (hzy2 : z ≠ -y) :
    ∃ a₀ b₀ : ℤ, z = a₀ • x + b₀ • y ∧ (a₀ = 1 ∨ a₀ = -1) ∧ (b₀ = 1 ∨ b₀ = -1) ∧
      2 * (a₀ * b₀) * bf a b c x y = -m := by
  obtain ⟨hB1, hB2⟩ := bf_bound hmin hx hy h1 h2
  obtain ⟨a₀, b₀, hdec⟩ := decomp hm hmin hx hy h1 h2 z
  have hq := hz
  rw [hdec, qf_comb, hx, hy] at hq
  set B := bf a b c x y with hBdef
  have bound : ∀ s t : ℤ, s ^ 2 * m + 2 * s * t * B + t ^ 2 * m = m → s ^ 2 ≤ 1 := by
    intro s t h
    have key : m * (3 * s ^ 2) ≤ m * 4 := by
      rcases le_total 0 (s * t) with hP | hP
      · nlinarith [mul_le_mul_of_nonneg_left hB1 hP, sq_nonneg (s - 2 * t),
          mul_nonneg hm.le (sq_nonneg (s - 2 * t))]
      · nlinarith [mul_le_mul_of_nonpos_left hB2 hP, sq_nonneg (s + 2 * t),
          mul_nonneg hm.le (sq_nonneg (s + 2 * t))]
    have := le_of_mul_le_mul_left key hm
    have hs := sq_nonneg s
    omega
  have ha : a₀ ^ 2 ≤ 1 := bound a₀ b₀ hq
  have hb : b₀ ^ 2 ≤ 1 := bound b₀ a₀ (by linarith)
  have ha3 : a₀ = -1 ∨ a₀ = 0 ∨ a₀ = 1 := by
    have h1 : -1 ≤ a₀ := by nlinarith
    have h2 : a₀ ≤ 1 := by nlinarith
    omega
  have hb3 : b₀ = -1 ∨ b₀ = 0 ∨ b₀ = 1 := by
    have h1 : -1 ≤ b₀ := by nlinarith
    have h2 : b₀ ≤ 1 := by nlinarith
    omega
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp [qf] at hz
    omega
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
  · exact ⟨-1, -1, hdec, Or.inr rfl, Or.inr rfl, by linear_combination hq⟩
  · exact absurd (by rw [hdec]; simp) hzx2
  · exact ⟨-1, 1, hdec, Or.inr rfl, Or.inl rfl, by linear_combination hq⟩
  · exact absurd (by rw [hdec]; simp) hzy2
  · exact absurd (by rw [hdec]; simp) hz0
  · exact absurd (by rw [hdec]; simp) hzy1
  · exact ⟨1, -1, hdec, Or.inl rfl, Or.inr rfl, by linear_combination hq⟩
  · exact absurd (by rw [hdec]; simp) hzx1
  · exact ⟨1, 1, hdec, Or.inl rfl, Or.inl rfl, by linear_combination hq⟩

/-- A positive definite integral binary form has at most three pairs ±v of minimal vectors. -/
private theorem three_pairs {a b c m : ℤ} (hm : 0 < m)
    (hmin : ∀ v : Fin 2 → ℤ, v ≠ 0 → m ≤ qf a b c v) {x y z w : Fin 2 → ℤ} (hx : qf a b c x = m) (hy : qf a b c y = m)
    (hz : qf a b c z = m) (hw : qf a b c w = m)
    (hxy1 : x ≠ y) (hxy2 : x ≠ -y) (hzx1 : z ≠ x) (hzx2 : z ≠ -x) (hzy1 : z ≠ y) (hzy2 : z ≠ -y)
    (hwx1 : w ≠ x) (hwx2 : w ≠ -x) (hwy1 : w ≠ y) (hwy2 : w ≠ -y)
    (hwz1 : w ≠ z) (hwz2 : w ≠ -z) : False := by
  obtain ⟨a₀, b₀, hzd, ha, hb, hzB⟩ :=
    third_minimal hm hmin hx hy hxy1 hxy2 hz hzx1 hzx2 hzy1 hzy2
  obtain ⟨a₁, b₁, hwd, ha1, hb1, hwB⟩ :=
    third_minimal hm hmin hx hy hxy1 hxy2 hw hwx1 hwx2 hwy1 hwy2
  have hB0 : bf a b c x y ≠ 0 := by
    intro h0
    rw [h0] at hzB
    linarith
  have hprod : a₀ * b₀ = a₁ * b₁ := by
    apply mul_right_cancel₀ hB0
    linarith
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
    rcases hb1 with rfl | rfl <;> first
      | exact hwz1 (hwd.trans hzd.symm)
      | (refine hwz2 ?_; rw [hwd, hzd]; module)
      | (exfalso; norm_num at hprod)

/-- A finite subgroup of GL(2,ℤ) preserves a positive definite integral quadratic form. -/
private theorem exists_invariant_form (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] :
    ∃ a b c : ℤ, (∀ v : Fin 2 → ℤ, v ≠ 0 → 0 < qf a b c v) ∧
      ∀ g ∈ G, ∀ v : Fin 2 → ℤ, qf a b c ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = qf a b c v := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let M : G → Matrix (Fin 2) (Fin 2) ℤ := fun g => ((g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  let Q : (Fin 2 → ℤ) → ℤ := fun v => ∑ g : G, ((M g *ᵥ v) 0 ^ 2 + (M g *ᵥ v) 1 ^ 2)
  have hQ : ∀ v, qf (∑ g : G, (M g 0 0 ^ 2 + M g 1 0 ^ 2))
      (∑ g : G, (M g 0 0 * M g 0 1 + M g 1 0 * M g 1 1))
      (∑ g : G, (M g 0 1 ^ 2 + M g 1 1 ^ 2)) v = Q v := by
    intro v
    simp only [qf, Q, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨∑ g : G, (M g 0 0 ^ 2 + M g 1 0 ^ 2), ∑ g : G, (M g 0 0 * M g 0 1 + M g 1 0 * M g 1 1),
    ∑ g : G, (M g 0 1 ^ 2 + M g 1 1 ^ 2), fun v hv => ?_, fun g hg v => ?_⟩
  · rw [hQ]
    have h1 : (M 1 *ᵥ v) 0 ^ 2 + (M 1 *ᵥ v) 1 ^ 2 ≤ Q v :=
      Finset.single_le_sum (f := fun g : G => (M g *ᵥ v) 0 ^ 2 + (M g *ᵥ v) 1 ^ 2)
        (fun g _ => by positivity) (Finset.mem_univ 1)
    have h2 : M 1 = 1 := rfl
    rw [h2, Matrix.one_mulVec] at h1
    have h3 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hcon
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1' : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (by funext i; fin_cases i <;> simp [h0, h1'])
    linarith
  · rw [hQ, hQ]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : G)) _ _ (fun x => ?_)
    have : M (x * ⟨g, hg⟩) = M x * (g : Matrix (Fin 2) (Fin 2) ℤ) := rfl
    simp only [Equiv.coe_mulRight, this, Matrix.mulVec_mulVec]

private theorem exists_min (a b c : ℤ) (hpos : ∀ v : Fin 2 → ℤ, v ≠ 0 → 0 < qf a b c v) :
    ∃ x : Fin 2 → ℤ, x ≠ 0 ∧ ∀ v : Fin 2 → ℤ, v ≠ 0 → qf a b c x ≤ qf a b c v := by
  classical
  have hne : ∃ n : ℕ, ∃ v : Fin 2 → ℤ, v ≠ 0 ∧ (qf a b c v).toNat = n :=
    ⟨_, Pi.single 0 1, by intro h; simpa using congrFun h 0, rfl⟩
  obtain ⟨x, hx0, hxn⟩ := Nat.find_spec hne
  refine ⟨x, hx0, fun v hv => ?_⟩
  have h3 := Nat.find_min' hne ⟨v, hv, rfl⟩
  have h1 := hpos x hx0
  have h2 := hpos v hv
  omega

private theorem dvd_two_of_two_lines (N : ℤ) (u v c c' : Fin 2 → ℤ) (hu : N ∣ c ⬝ᵥ u) (hv : N ∣ c' ⬝ᵥ v)
    (huv : u = v ∨ u = -v) (hdet : (c 0 * c' 1 - c 1 * c' 0) ∣ 2) :
    N ∣ 2 * u 0 ∧ N ∣ 2 * u 1 := by
  have hv' : N ∣ c' ⬝ᵥ u := by
    rcases huv with rfl | rfl
    · exact hv
    · rw [dotProduct_neg]; exact (dvd_neg).mpr hv
  obtain ⟨k, hk⟩ := hdet
  simp only [dotProduct, Fin.sum_univ_two] at hu hv'
  constructor
  · have : 2 * u 0 = k * (c' 1 * (c 0 * u 0 + c 1 * u 1) - c 1 * (c' 0 * u 0 + c' 1 * u 1)) := by
      linear_combination u 0 * hk
    rw [this]
    exact Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left hu _) (Dvd.dvd.mul_left hv' _)) _
  · have : 2 * u 1 = k * (c 0 * (c' 0 * u 0 + c' 1 * u 1) - c' 0 * (c 0 * u 0 + c 1 * u 1)) := by
      linear_combination u 1 * hk
    rw [this]
    exact Dvd.dvd.mul_left (dvd_sub (Dvd.dvd.mul_left hv' _) (Dvd.dvd.mul_left hu _)) _

/-- For N ≥ 3, the orbit of a vector that is primitive mod N cannot meet the kernel of every
functional mod N. (A G-invariant form has at most three pairs of minimal vectors.) -/
private theorem no_all_lines (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (N : ℤ) (hN : 3 ≤ N)
    (s₀ : Fin 2 → ℤ) (hcop : ∃ e : Fin 2 → ℤ, ∃ γ : ℤ, e ⬝ᵥ s₀ + γ * N = 1)
    (H : ∀ c : Fin 2 → ℤ, ∃ g ∈ G, N ∣ c ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀)) : False := by
  obtain ⟨a, b, c, hpos, hinv⟩ := exists_invariant_form G
  obtain ⟨x, hx0, hmin⟩ := exists_min a b c hpos
  have hm : 0 < qf a b c x := hpos x hx0
  -- no minimal vector has N ∣ 2v
  have hprim : ∀ v : Fin 2 → ℤ, qf a b c v = qf a b c x → ¬(N ∣ 2 * v 0 ∧ N ∣ 2 * v 1) := by
    rintro v hv ⟨⟨y0, h0⟩, ⟨y1, h1⟩⟩
    have hy : (2 : ℤ) • v = N • ![y0, y1] := by
      funext i; fin_cases i <;> simp [h0, h1]
    have hq := congrArg (qf a b c) hy
    rw [qf_smul, qf_smul, hv] at hq
    have hy0 : (![y0, y1] : Fin 2 → ℤ) ≠ 0 := by
      intro h
      have hz : qf a b c (0 : Fin 2 → ℤ) = 0 := by simp [qf]
      rw [h, hz, mul_zero] at hq
      linarith
    have h1' := hmin _ hy0
    have h9 : 9 * qf a b c ![y0, y1] ≤ N ^ 2 * qf a b c ![y0, y1] :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hpos _ hy0).le
    linarith
  -- transfer from s₀ to the minimal vector x
  obtain ⟨g₀, hg₀, hdet⟩ := H ![-x 1, x 0]
  have hdet' : N ∣ x 0 * ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 1
      - x 1 * ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 0 := by
    have e : (![-x 1, x 0] : Fin 2 → ℤ) ⬝ᵥ ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀)
        = x 0 * ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 1
          - x 1 * ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 0 := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    rwa [e] at hdet
  have H' : ∀ c' : Fin 2 → ℤ, ∃ h ∈ G, N ∣ c' ⬝ᵥ ((h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x) := by
    intro c'
    obtain ⟨g, hg, hc⟩ := H c'
    refine ⟨g * g₀⁻¹, G.mul_mem hg (G.inv_mem hg₀), ?_⟩
    have hgs : (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀
        = ((g * g₀⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
          *ᵥ ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
    obtain ⟨e, γ, he⟩ := hcop
    have he' : (e ᵥ* ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))
        ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) + γ * N = 1 := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec]
      exact he
    rw [hgs] at hc he'
    generalize ((g * g₀⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = h at hc he' ⊢
    generalize (e ᵥ* ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) = e' at he'
    generalize ((g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) = y at hdet' hc he'
    have hdetwu : N ∣ (h *ᵥ x) 0 * (h *ᵥ y) 1 - (h *ᵥ x) 1 * (h *ᵥ y) 0 := by
      have : (h *ᵥ x) 0 * (h *ᵥ y) 1 - (h *ᵥ x) 1 * (h *ᵥ y) 0
          = (h 0 0 * h 1 1 - h 0 1 * h 1 0) * (x 0 * y 1 - x 1 * y 0) := by
        simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [this]; exact Dvd.dvd.mul_left hdet' _
    generalize h *ᵥ x = w at hdetwu ⊢
    generalize h *ᵥ y = u at hdetwu hc he'
    simp only [dotProduct, Fin.sum_univ_two] at hc he' ⊢
    have k0 : N ∣ (c' 0 * w 0 + c' 1 * w 1) * u 0 := by
      have : (c' 0 * w 0 + c' 1 * w 1) * u 0
          = (c' 0 * u 0 + c' 1 * u 1) * w 0 - c' 1 * (w 0 * u 1 - w 1 * u 0) := by ring
      rw [this]; exact dvd_sub (Dvd.dvd.mul_right hc _) (Dvd.dvd.mul_left hdetwu _)
    have k1 : N ∣ (c' 0 * w 0 + c' 1 * w 1) * u 1 := by
      have : (c' 0 * w 0 + c' 1 * w 1) * u 1
          = (c' 0 * u 0 + c' 1 * u 1) * w 1 + c' 0 * (w 0 * u 1 - w 1 * u 0) := by ring
      rw [this]; exact dvd_add (Dvd.dvd.mul_right hc _) (Dvd.dvd.mul_left hdetwu _)
    have : c' 0 * w 0 + c' 1 * w 1 = (c' 0 * w 0 + c' 1 * w 1) * u 0 * e' 0
        + (c' 0 * w 0 + c' 1 * w 1) * u 1 * e' 1 + (c' 0 * w 0 + c' 1 * w 1) * γ * N := by
      linear_combination (-(c' 0 * w 0 + c' 1 * w 1)) * he'
    rw [this]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right k0 _) (Dvd.dvd.mul_right k1 _))
      (Dvd.intro_left _ rfl)
  obtain ⟨h1, hh1, d1⟩ := H' ![1, 0]
  obtain ⟨h2, hh2, d2⟩ := H' ![0, 1]
  obtain ⟨h3, hh3, d3⟩ := H' ![1, 1]
  obtain ⟨h4, hh4, d4⟩ := H' ![1, -1]
  have q1 := hinv h1 hh1 x
  have q2 := hinv h2 hh2 x
  have q3 := hinv h3 hh3 x
  have q4 := hinv h4 hh4 x
  have e12 : ((![1, 0] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 1
      - (![1, 0] : Fin 2 → ℤ) 1 * (![0, 1] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  have e31 : ((![1, 1] : Fin 2 → ℤ) 0 * (![1, 0] : Fin 2 → ℤ) 1
      - (![1, 1] : Fin 2 → ℤ) 1 * (![1, 0] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  have e32 : ((![1, 1] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 1
      - (![1, 1] : Fin 2 → ℤ) 1 * (![0, 1] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  have e41 : ((![1, -1] : Fin 2 → ℤ) 0 * (![1, 0] : Fin 2 → ℤ) 1
      - (![1, -1] : Fin 2 → ℤ) 1 * (![1, 0] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  have e42 : ((![1, -1] : Fin 2 → ℤ) 0 * (![0, 1] : Fin 2 → ℤ) 1
      - (![1, -1] : Fin 2 → ℤ) 1 * (![0, 1] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  have e43 : ((![1, -1] : Fin 2 → ℤ) 0 * (![1, 1] : Fin 2 → ℤ) 1
      - (![1, -1] : Fin 2 → ℤ) 1 * (![1, 1] : Fin 2 → ℤ) 0) ∣ 2 := by norm_num
  exact three_pairs hm hmin q1 q2 q3 q4
    (fun h => hprim _ q1 (dvd_two_of_two_lines N _ _ _ _ d1 d2 (Or.inl h) e12))
    (fun h => hprim _ q1 (dvd_two_of_two_lines N _ _ _ _ d1 d2 (Or.inr h) e12))
    (fun h => hprim _ q3 (dvd_two_of_two_lines N _ _ _ _ d3 d1 (Or.inl h) e31))
    (fun h => hprim _ q3 (dvd_two_of_two_lines N _ _ _ _ d3 d1 (Or.inr h) e31))
    (fun h => hprim _ q3 (dvd_two_of_two_lines N _ _ _ _ d3 d2 (Or.inl h) e32))
    (fun h => hprim _ q3 (dvd_two_of_two_lines N _ _ _ _ d3 d2 (Or.inr h) e32))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d1 (Or.inl h) e41))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d1 (Or.inr h) e41))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d2 (Or.inl h) e42))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d2 (Or.inr h) e42))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d3 (Or.inl h) e43))
    (fun h => hprim _ q4 (dvd_two_of_two_lines N _ _ _ _ d4 d3 (Or.inr h) e43))

/-! ### Scaling a lattice by an integer -/

/-- The lattice m·T. -/
private def scale (m : ℤ) (T : Sublattice) : Sublattice := T.map (zsmulAddGroupHom m)

private theorem mem_scale {m : ℤ} {T : Sublattice} {x : Fin 2 → ℤ} :
    x ∈ scale m T ↔ ∃ t ∈ T, m • t = x := by
  simp [scale, AddSubgroup.mem_map]

private theorem spots_scale (m : ℤ) (T : Sublattice) (k : Fin 2 → ℚ) :
    k ∈ spots (scale m T) ↔ (m : ℚ) • k ∈ spots T := by
  constructor
  · intro h t ht
    obtain ⟨n, hn⟩ := h _ (mem_scale.mpr ⟨t, ht, rfl⟩)
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := mem_scale.mp hx
    obtain ⟨n, hn⟩ := h t ht
    refine ⟨n, ?_⟩
    rw [← hn]
    simp [dotProduct, Fin.sum_univ_two]
    ring

private theorem domain_scale (g : GL (Fin 2) ℤ) (m : ℤ) (T : Sublattice) :
    domain g (scale m T) = scale m (domain g T) := by
  ext x
  simp only [mem_domain, mem_scale]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [Matrix.mulVec_smul]⟩

private theorem overlay_scale (G : Subgroup (GL (Fin 2) ℤ)) (m : ℤ) (T : Sublattice) (k : Fin 2 → ℚ) :
    k ∈ overlay G (scale m T) ↔ (m : ℚ) • k ∈ overlay G T := by
  simp only [overlay, Set.mem_iUnion, domain_scale, spots_scale]

private theorem overlay_of_scale (G : Subgroup (GL (Fin 2) ℤ)) {m : ℤ} (hm : m ≠ 0) {T T' : Sublattice}
    (h : overlay G (scale m T) = overlay G (scale m T')) : overlay G T = overlay G T' := by
  ext k
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have e : k = (m : ℚ) • ((m : ℚ)⁻¹ • k) := by rw [smul_smul, mul_inv_cancel₀ hmq, one_smul]
  rw [e, ← overlay_scale, ← overlay_scale, h]

private theorem scale_injective {m : ℤ} (hm : m ≠ 0) {T T' : Sublattice} (h : scale m T = scale m T') :
    T = T' := by
  have key : ∀ {A B : Sublattice}, scale m A = scale m B → A ≤ B := by
    intro A B hAB t ht
    have : m • t ∈ scale m B := hAB ▸ mem_scale.mpr ⟨t, ht, rfl⟩
    obtain ⟨t', ht', he⟩ := mem_scale.mp this
    have : t' = t := by
      funext i
      have := congrFun he i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ hm this
    rwa [← this]
  exact le_antisymm (key h) (key h.symm)

private theorem scale_comap {m : ℤ} {S : Sublattice} (hdiv : ∀ v ∈ S, m ∣ v 0 ∧ m ∣ v 1) :
    scale m (S.comap (zsmulAddGroupHom m)) = S := by
  ext x
  rw [mem_scale]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hdiv x hx
    have he : m • (![a, b] : Fin 2 → ℤ) = x := by
      funext i; fin_cases i <;> simp [ha, hb]
    exact ⟨![a, b], by rw [AddSubgroup.mem_comap]; simpa [he] using hx, he⟩

/-- Every pair of finite-index lattices is a common multiple of a pair with no common prime. -/
private theorem exists_reduced (S S' : Sublattice) [hS : S.FiniteIndex] [S'.FiniteIndex] :
    ∃ (m : ℤ) (T T' : Sublattice), m ≠ 0 ∧ scale m T = S ∧ scale m T' = S' ∧ T.FiniteIndex ∧
      T'.FiniteIndex ∧ ¬∃ p : ℕ, p.Prime ∧ InMul p T ∧ InMul p T' := by
  let e0 := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0
  let e1 := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1
  obtain ⟨m, hmC, hm⟩ := int_subgroup_gen (S.map e0 ⊔ S.map e1 ⊔ S'.map e0 ⊔ S'.map e1)
  have hS0 : ∀ v ∈ S, m ∣ v 0 ∧ m ∣ v 1 := fun v hv =>
    ⟨hm _ (le_sup_left (a := S.map e0 ⊔ S.map e1 ⊔ S'.map e0)
        (le_sup_left (a := S.map e0 ⊔ S.map e1)
          (le_sup_left (a := S.map e0) (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩)))),
      hm _ (le_sup_left (a := S.map e0 ⊔ S.map e1 ⊔ S'.map e0)
        (le_sup_left (a := S.map e0 ⊔ S.map e1)
          (le_sup_right (a := S.map e0) (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩))))⟩
  have hS'0 : ∀ v ∈ S', m ∣ v 0 ∧ m ∣ v 1 := fun v hv =>
    ⟨hm _ (le_sup_left (a := S.map e0 ⊔ S.map e1 ⊔ S'.map e0)
        (le_sup_right (a := S.map e0 ⊔ S.map e1) (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩))),
      hm _ (le_sup_right (a := S.map e0 ⊔ S.map e1 ⊔ S'.map e0)
        (AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩))⟩
  have hm0 : m ≠ 0 := by
    intro h0
    have := (hS0 _ (S.nsmul_index_mem (Pi.single 0 1))).1
    rw [h0, zero_dvd_iff] at this
    simp at this
    exact hS.index_ne_zero this
  have hT := scale_comap hS0
  have hT' := scale_comap hS'0
  refine ⟨m, S.comap (zsmulAddGroupHom m), S'.comap (zsmulAddGroupHom m), hm0, hT, hT',
    AddSubgroup.finiteIndex_of_le (H := S) (fun v hv => by
      rw [AddSubgroup.mem_comap]; exact S.zsmul_mem hv m),
    AddSubgroup.finiteIndex_of_le (H := S') (fun v hv => by
      rw [AddSubgroup.mem_comap]; exact S'.zsmul_mem hv m), ?_⟩
  rintro ⟨p, hp, hpT, hpT'⟩
  -- then p·m divides every coordinate, so p·m ∣ m
  have hall : ∀ x ∈ S.map e0 ⊔ S.map e1 ⊔ S'.map e0 ⊔ S'.map e1, (p : ℤ) * m ∣ x := by
    have hle : S.map e0 ⊔ S.map e1 ⊔ S'.map e0 ⊔ S'.map e1
        ≤ AddSubgroup.zmultiples ((p : ℤ) * m) := by
      have aux : ∀ (U V : Sublattice), scale m V = U → InMul p V → ∀ i : Fin 2,
          U.map (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i)
            ≤ AddSubgroup.zmultiples ((p : ℤ) * m) := by
        rintro U V rfl hV i x hx
        obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hx
        obtain ⟨t, ht, rfl⟩ := mem_scale.mp hv
        rw [Int.mem_zmultiples_iff]
        have hti : (p : ℤ) ∣ t i := by
          fin_cases i
          · exact (hV t ht).1
          · exact (hV t ht).2
        obtain ⟨j, hj⟩ := hti
        exact ⟨j, by simp [hj]; ring⟩
      exact sup_le (sup_le (sup_le (aux S _ hT hpT 0) (aux S _ hT hpT 1)) (aux S' _ hT' hpT' 0))
        (aux S' _ hT' hpT' 1)
    intro x hx
    exact Int.mem_zmultiples_iff.mp (hle hx)
  obtain ⟨k, hk⟩ := hall m hmC
  have h1 : (p : ℤ) * k = 1 := by
    apply mul_left_cancel₀ hm0
    linear_combination -hk
  have hp1 : (p : ℤ) ∣ 1 := Dvd.intro _ h1
  have : p ∣ 1 := by exact_mod_cast hp1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- If c/N is a spot of S and the spots of S lie in the overlay of S', then some domain of S'
lies in the kernel of c mod N. -/
private theorem dvd_of_spot (G : Subgroup (GL (Fin 2) ℤ)) (S S' : Sublattice) {N : ℤ} (hN : N ≠ 0)
    (hsub : spots S ⊆ overlay G S') (c : Fin 2 → ℤ) (hk : (fun i => (c i : ℚ) / N) ∈ spots S) :
    ∃ g ∈ G, ∀ s ∈ S', N ∣ c ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) := by
  have := hsub hk
  simp only [overlay, Set.mem_iUnion] at this
  obtain ⟨g, hg, hkg⟩ := this
  exact ⟨g, hg, fun s hs => (div_dot_iff c _ hN).mp (hkg _ (mem_domain.mpr ⟨s, hs, rfl⟩))⟩

/-- If S ⊆ Nℤ² and the spots of S lie in the overlay of S', then the G-orbit of every vector of
S' meets the kernel of every functional mod N. -/
private theorem lines_of_div (G : Subgroup (GL (Fin 2) ℤ)) (S S' : Sublattice) (N : ℤ) (hN : N ≠ 0)
    (hsub : spots S ⊆ overlay G S') (hS : ∀ v ∈ S, N ∣ v 0 ∧ N ∣ v 1) {s₀ : Fin 2 → ℤ}
    (hs₀ : s₀ ∈ S') (c : Fin 2 → ℤ) :
    ∃ g ∈ G, N ∣ c ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) := by
  have hk : (fun i => (c i : ℚ) / N) ∈ spots S := by
    intro s hs
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hS s hs
    refine (div_dot_iff c s hN).mpr ⟨c 0 * a + c 1 * b, ?_⟩
    simp only [dotProduct, Fin.sum_univ_two, ha, hb]
    ring
  obtain ⟨g, hg, h⟩ := dvd_of_spot G S S' hN hsub c hk
  exact ⟨g, hg, h s₀ hs₀⟩

/-! ### p = 2: an element of order 3 -/

private theorem zmod2_order3 : ∀ a b c d : ZMod 2, a + d = 1 → a * d - b * c = 1 →
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 3 = 1 ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 := by
  decide

private theorem zmod2_trace : ∀ g00 g01 g10 g11 h00 h01 h10 h11 x0 x1 y0 y1 z0 z1 : ZMod 2,
    ¬(x0 = 0 ∧ x1 = 0) → ¬(y0 = 0 ∧ y1 = 0) → ¬(z0 = 0 ∧ z1 = 0) →
    x0 = 0 → y1 = 0 → z0 + z1 = 0 →
    g00 * x0 + g01 * x1 = y0 → g10 * x0 + g11 * x1 = y1 →
    h00 * x0 + h01 * x1 = z0 → h10 * x0 + h11 * x1 = z1 →
    g00 * g11 - g01 * g10 = 1 → h00 * h11 - h01 * h10 = 1 →
    g00 + g11 = 1 ∨ h00 + h11 = 1 ∨ (h00 * g00 + h01 * g10) + (h10 * g01 + h11 * g11) = 1 := by
  intro g00 g01 g10 g11 h00 h01 h10 h11 x0 x1 y0 y1 z0 z1 nx ny nz hx hy hz e1 e2 e3 e4 dg dh
  have L1 : ∀ a b : ZMod 2, ¬(a = 0 ∧ b = 0) → a = 0 → b = 1 := by decide
  have L1' : ∀ a b : ZMod 2, ¬(a = 0 ∧ b = 0) → b = 0 → a = 1 := by decide
  have L2 : ∀ a b : ZMod 2, ¬(a = 0 ∧ b = 0) → a + b = 0 → a = 1 ∧ b = 1 := by decide
  have hx1 := L1 x0 x1 nx hx
  have hy0 := L1' y0 y1 ny hy
  obtain ⟨hz0, hz1⟩ := L2 z0 z1 nz hz
  rw [hx, hx1, hy0] at e1
  rw [hx, hx1, hy] at e2
  rw [hx, hx1, hz0] at e3
  rw [hx, hx1, hz1] at e4
  simp only [mul_zero, mul_one, zero_add] at e1 e2 e3 e4
  rw [e1, e2] at dg
  rw [e3, e4] at dh
  rw [e1, e2, e3, e4]
  clear nx ny nz hx hy hz e1 e2 e3 e4 hx1 hy0 hz0 hz1 L1 L1' L2
  revert g00 g10 h00 h10
  decide

/-- An element of a finite subgroup of GL(2,ℤ) with odd trace has order divisible by 3; a power
of it has order 3. -/
private theorem order_three_of_odd_trace (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] {σ : GL (Fin 2) ℤ}
    (hσ : σ ∈ G) (htr : (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 2)
      + (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod 2) = 1) :
    ∃ ρ ∈ G, orderOf ρ = 3 := by
  let F : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    (Int.castRingHom (ZMod 2)).mapMatrix
  have hF : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2), F M i j = ((M i j : ℤ) : ZMod 2) := by
    intro M i j; simp [F]
  have hdet : (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 2) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
      - ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) = 1 := by
    have hu : IsUnit (σ : Matrix (Fin 2) (Fin 2) ℤ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp σ.isUnit
    rw [Matrix.det_fin_two] at hu
    rcases Int.isUnit_iff.mp hu with h | h
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      push_cast at this; exact this
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      push_cast at this; rw [this]; decide
  have heta : F σ = !![F σ 0 0, F σ 0 1; F σ 1 0, F σ 1 1] := Matrix.eta_fin_two _
  obtain ⟨h3, hne⟩ := zmod2_order3 (F σ 0 0) (F σ 0 1) (F σ 1 0) (F σ 1 1)
    (by rw [hF, hF]; exact htr) (by rw [hF, hF, hF, hF]; exact hdet)
  rw [← heta] at h3 hne
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf (F σ) = 3 := orderOf_eq_prime h3 hne
  have hfin : orderOf σ ≠ 0 := by
    obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨σ, hσ⟩ : G))
    have hσn : σ ^ n = 1 := by simpa using congrArg Subtype.val hn
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn0, hσn⟩).orderOf_pos.ne'
  have hdvd : 3 ∣ orderOf σ := by
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  exact ⟨σ ^ (orderOf σ / 3), G.pow_mem hσ _, orderOf_pow_orderOf_div hfin hdvd⟩

private theorem not_both_even (g : GL (Fin 2) ℤ) (s : Fin 2 → ℤ) (hs : ¬((2 : ℤ) ∣ s 0 ∧ (2 : ℤ) ∣ s 1)) :
    ¬((2 : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) 0 ∧
      (2 : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) 1) := by
  rintro ⟨h0, h1⟩
  apply hs
  have e : ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) = s := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s = u at h0 h1 e
  generalize ((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = B at e
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  exact ⟨⟨B 0 0 * a + B 0 1 * b, by rw [← e0, ha, hb]; ring⟩,
    ⟨B 1 0 * a + B 1 1 * b, by rw [← e1, ha, hb]; ring⟩⟩

/-- If the orbit of a vector that is odd mod 2 meets the kernel of every functional mod 2,
then G contains an element of order 3. -/
private theorem order_three_of_mod_two (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (s₀ : Fin 2 → ℤ)
    (hs : ¬((2 : ℤ) ∣ s₀ 0 ∧ (2 : ℤ) ∣ s₀ 1))
    (H : ∀ c : Fin 2 → ℤ, ∃ g ∈ G, (2 : ℤ) ∣ c ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀)) :
    ∃ ρ ∈ G, orderOf ρ = 3 := by
  obtain ⟨g₁, hg₁, d1⟩ := H ![1, 0]
  obtain ⟨g₂, hg₂, d2⟩ := H ![0, 1]
  obtain ⟨g₃, hg₃, d3⟩ := H ![1, 1]
  have n1 := not_both_even g₁ s₀ hs
  have n2 := not_both_even g₂ s₀ hs
  have n3 := not_both_even g₃ s₀ hs
  have e2 : ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((g₁ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) = (g₂ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  have e3 : ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((g₁ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) = (g₃ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  have hg : g₂ * g₁⁻¹ ∈ G := G.mul_mem hg₂ (G.inv_mem hg₁)
  have hh : g₃ * g₁⁻¹ ∈ G := G.mul_mem hg₃ (G.inv_mem hg₁)
  have hhg : (g₃ * g₁⁻¹) * (g₂ * g₁⁻¹) ∈ G := G.mul_mem hh hg
  have detz : ∀ σ : GL (Fin 2) ℤ, (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 2)
      * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
      - ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) = 1 := by
    intro σ
    have hu : IsUnit (σ : Matrix (Fin 2) (Fin 2) ℤ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp σ.isUnit
    rw [Matrix.det_fin_two] at hu
    rcases Int.isUnit_iff.mp hu with h | h
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      push_cast at this; exact this
    · have := congrArg (Int.cast : ℤ → ZMod 2) h
      push_cast at this; rw [this]; decide
  generalize (g₁ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = x at d1 n1 e2 e3
  generalize (g₂ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = y at d2 n2 e2
  generalize (g₃ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = z at d3 n3 e3
  have dA := detz (g₂ * g₁⁻¹)
  have dB := detz (g₃ * g₁⁻¹)
  have trAB : (((g₃ * g₁⁻¹ * (g₂ * g₁⁻¹) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)
      = ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0
          * ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0
        + ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
          * ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have trAB' : (((g₃ * g₁⁻¹ * (g₂ * g₁⁻¹) : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
      = ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0
          * ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1
        + ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1
          * ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  generalize hA : ((g₂ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A at e2 dA trAB trAB'
  generalize hB : ((g₃ * g₁⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = B at e3 dB trAB trAB'
  have c0 : ∀ t : ℤ, ((t : ZMod 2) = 0) ↔ (2 : ℤ) ∣ t := fun t =>
    ZMod.intCast_zmod_eq_zero_iff_dvd t 2
  have D1 : ((x 0 : ℤ) : ZMod 2) = 0 := (c0 _).mpr (by simpa [dotProduct, Fin.sum_univ_two] using d1)
  have D2 : ((y 1 : ℤ) : ZMod 2) = 0 := (c0 _).mpr (by simpa [dotProduct, Fin.sum_univ_two] using d2)
  have D3 : ((z 0 : ℤ) : ZMod 2) + ((z 1 : ℤ) : ZMod 2) = 0 := by
    have : (((z 0 + z 1 : ℤ)) : ZMod 2) = 0 :=
      (c0 _).mpr (by simpa [dotProduct, Fin.sum_univ_two] using d3)
    push_cast at this; exact this
  have E2a : ((A 0 0 : ℤ) : ZMod 2) * ((x 0 : ℤ) : ZMod 2) + ((A 0 1 : ℤ) : ZMod 2) * ((x 1 : ℤ) : ZMod 2)
      = ((y 0 : ℤ) : ZMod 2) := by
    have := congrArg (Int.cast : ℤ → ZMod 2) (congrFun e2 0)
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at this
    push_cast at this; exact this
  have E2b : ((A 1 0 : ℤ) : ZMod 2) * ((x 0 : ℤ) : ZMod 2) + ((A 1 1 : ℤ) : ZMod 2) * ((x 1 : ℤ) : ZMod 2)
      = ((y 1 : ℤ) : ZMod 2) := by
    have := congrArg (Int.cast : ℤ → ZMod 2) (congrFun e2 1)
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at this
    push_cast at this; exact this
  have E3a : ((B 0 0 : ℤ) : ZMod 2) * ((x 0 : ℤ) : ZMod 2) + ((B 0 1 : ℤ) : ZMod 2) * ((x 1 : ℤ) : ZMod 2)
      = ((z 0 : ℤ) : ZMod 2) := by
    have := congrArg (Int.cast : ℤ → ZMod 2) (congrFun e3 0)
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at this
    push_cast at this; exact this
  have E3b : ((B 1 0 : ℤ) : ZMod 2) * ((x 0 : ℤ) : ZMod 2) + ((B 1 1 : ℤ) : ZMod 2) * ((x 1 : ℤ) : ZMod 2)
      = ((z 1 : ℤ) : ZMod 2) := by
    have := congrArg (Int.cast : ℤ → ZMod 2) (congrFun e3 1)
    simp only [mulVec, dotProduct, Fin.sum_univ_two] at this
    push_cast at this; exact this
  have key := zmod2_trace ((A 0 0 : ℤ) : ZMod 2) ((A 0 1 : ℤ) : ZMod 2) ((A 1 0 : ℤ) : ZMod 2)
    ((A 1 1 : ℤ) : ZMod 2) ((B 0 0 : ℤ) : ZMod 2) ((B 0 1 : ℤ) : ZMod 2) ((B 1 0 : ℤ) : ZMod 2)
    ((B 1 1 : ℤ) : ZMod 2) ((x 0 : ℤ) : ZMod 2) ((x 1 : ℤ) : ZMod 2) ((y 0 : ℤ) : ZMod 2)
    ((y 1 : ℤ) : ZMod 2) ((z 0 : ℤ) : ZMod 2) ((z 1 : ℤ) : ZMod 2)
    (by rw [c0, c0]; exact n1) (by rw [c0, c0]; exact n2) (by rw [c0, c0]; exact n3)
    D1 D2 D3 E2a E2b E3a E3b dA dB
  rcases key with k | k | k
  · exact order_three_of_odd_trace G hg (by rw [hA]; exact k)
  · exact order_three_of_odd_trace G hh (by rw [hB]; exact k)
  · refine order_three_of_odd_trace G hhg ?_
    rw [trAB, trAB']
    push_cast
    exact k

/-! ### A mimic pair forces a 3-fold rotation -/

private theorem coprime_of_not_inMul {p : ℕ} (hp : p.Prime) {s : Fin 2 → ℤ}
    (hs : ¬((p : ℤ) ∣ s 0 ∧ (p : ℤ) ∣ s 1)) :
    ∃ e : Fin 2 → ℤ, ∃ γ : ℤ, e ⬝ᵥ s + γ * (p : ℤ) = 1 := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [not_and_or] at hs
  rcases hs with h | h
  · obtain ⟨a, b, hab⟩ := hpp.coprime_iff_not_dvd.mpr h
    exact ⟨![b, 0], a, by simp [dotProduct, Fin.sum_univ_two]; linarith⟩
  · obtain ⟨a, b, hab⟩ := hpp.coprime_iff_not_dvd.mpr h
    exact ⟨![0, b], a, by simp [dotProduct, Fin.sum_univ_two]; linarith⟩

private theorem order_three_of_inMul (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (T T' : Sublattice)
    (p : ℕ) (hp : p.Prime) (hsub : spots T ⊆ overlay G T') (hT : InMul p T)
    (hT' : ¬ InMul p T') : ∃ ρ ∈ G, orderOf ρ = 3 := by
  simp only [InMul, not_forall] at hT'
  obtain ⟨s₀, hs₀, hns⟩ := hT'
  have H := fun c => lines_of_div G T T' (p : ℤ) (by exact_mod_cast hp.ne_zero) hsub hT hs₀ c
  by_cases h2 : p = 2
  · subst h2
    exact order_three_of_mod_two G s₀ (by simpa using hns) (by simpa using H)
  · exfalso
    have h3 : (3 : ℤ) ≤ (p : ℤ) := by
      have := hp.two_le
      omega
    exact no_all_lines G p h3 s₀ (coprime_of_not_inMul hp hns) H

private theorem order_three_of_reduced (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (T T' : Sublattice)
    [T.FiniteIndex] [T'.FiniteIndex] (hov : overlay G T = overlay G T')
    (hne : ¬∃ g ∈ G, domain g T = T')
    (hred : ¬∃ p : ℕ, p.Prime ∧ InMul p T ∧ InMul p T') : ∃ ρ ∈ G, orderOf ρ = 3 := by
  have hself : ∀ U : Sublattice, spots U ⊆ overlay G U := fun U k hk => by
    simp only [overlay, Set.mem_iUnion]
    exact ⟨1, G.one_mem, by rwa [domain_one]⟩
  have hsub : spots T ⊆ overlay G T' := (hself T).trans hov.subset
  have hsub' : spots T' ⊆ overlay G T := (hself T').trans hov.symm.subset
  have cov : ∀ U V : Sublattice, spots U ⊆ overlay G V →
      spots U ⊆ ⋃ W ∈ {W : Sublattice | ∃ g ∈ G, W = domain g V}, spots W := by
    intro U V h k hk
    have := h hk
    simp only [overlay, Set.mem_iUnion] at this
    obtain ⟨g, hg, hkg⟩ := this
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨g, hg, rfl⟩, hkg⟩
  rcases cover_dichotomy T _ (cov T T' hsub) with ⟨W, ⟨g, hg, rfl⟩, hW⟩ | ⟨p, hp, hpT⟩
  · rcases cover_dichotomy T' _ (cov T' T hsub') with ⟨W, ⟨h, hh, rfl⟩, hW'⟩ | ⟨q, hq, hqT'⟩
    · exfalso
      apply hne
      have h1 : domain (g * h) T ≤ T := by
        rw [domain_mul]; exact (domain_mono g hW').trans hW
      have h2 : T ≤ domain (g * h)⁻¹ T := by
        have := domain_mono (g * h)⁻¹ h1
        rwa [← domain_mul, inv_mul_cancel, domain_one] at this
      have h3 := domain_eq_of_le G (G.inv_mem (G.mul_mem hg hh)) h2
      have h4 : domain (g * h) T = T := by
        have := congrArg (domain (g * h)) h3
        rw [← domain_mul, mul_inv_cancel, domain_one] at this
        exact this.symm
      have h5 : domain g T' = T := by
        refine le_antisymm hW ?_
        calc T = domain g (domain h T) := by rw [← domain_mul, h4]
          _ ≤ domain g T' := domain_mono g hW'
      exact ⟨g⁻¹, G.inv_mem hg, by rw [← h5, ← domain_mul, inv_mul_cancel, domain_one]⟩
    · exact order_three_of_inMul G T' T q hq hsub' hqT' (fun hT => hred ⟨q, hq, hT, hqT'⟩)
  · exact order_three_of_inMul G T T' p hp hsub hpT (fun hT' => hred ⟨p, hp, hpT, hT'⟩)

/-- H2, first half of necessity: a mimic pair can only exist if G contains an element of
order 3. In particular there is no mimic for the square, rectangular and oblique point groups. -/
theorem order_three_of_mimic (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex)
    (h : overlay G S = overlay G S' ∧ ¬∃ g ∈ G, domain g S = S') :
    ∃ ρ ∈ G, orderOf ρ = 3 := by
  obtain ⟨m, T, T', hm, rfl, rfl, hT, hT', hred⟩ := exists_reduced S S'
  refine order_three_of_reduced G T T' (overlay_of_scale G hm h.1) ?_ hred
  rintro ⟨g, hg, hgT⟩
  exact h.2 ⟨g, hg, by rw [domain_scale, hgT]⟩

/-! ## Necessity, second half: the structure of a mimic pair -/

private theorem rot3_trace_det (A : Matrix (Fin 2) (Fin 2) ℤ) (h3 : A * A * A = 1) (h1 : A ≠ 1) :
    A 0 0 + A 1 1 = -1 ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := rot3_matrix A h3 h1
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne, Matrix.zero_apply, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
    not_false_eq_true] at e00 e01
  have ht : A 0 0 + A 1 1 = -1 := by
    by_contra hne
    have hne' : A 0 0 + A 1 1 + 1 ≠ 0 := fun h => hne (by linarith)
    have h01 : A 0 1 = 0 := by
      have : (A 0 0 + A 1 1 + 1) * A 0 1 = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_left hne'
    rw [h01] at e00
    nlinarith [sq_nonneg (2 * A 0 0 + 1)]
  refine ⟨ht, ?_⟩
  have hw : A 1 1 = -1 - A 0 0 := by linarith
  rw [hw]
  linear_combination (-1 : ℤ) * e00

private theorem rho_trace_det {ρ : GL (Fin 2) ℤ} (h3 : orderOf ρ = 3) :
    (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 + (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 ∧
      (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
        - (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
  have hp : ρ ^ 3 = 1 := h3 ▸ pow_orderOf_eq_one ρ
  have hA : (ρ : Matrix (Fin 2) (Fin 2) ℤ) * ρ * ρ = 1 := by
    have := congrArg Units.val hp
    simpa [pow_succ] using this
  have h1 : (ρ : Matrix (Fin 2) (Fin 2) ℤ) ≠ 1 := by
    intro h
    have : ρ = 1 := Units.ext h
    rw [this, orderOf_one] at h3
    norm_num at h3
  exact rot3_trace_det _ hA h1

/-- The form ν(v) = det(v, ρv), written out. -/
private def nu (ρ : GL (Fin 2) ℤ) (v : Fin 2 → ℤ) : ℤ :=
  (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v 0 ^ 2
    + ((ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * v 0 * v 1
    - (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v 1 ^ 2

/-- ν is invariant under the whole group: a G-invariant quadratic form is proportional to it. -/
private theorem nu_invariant (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] {ρ : GL (Fin 2) ℤ}
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) {g : GL (Fin 2) ℤ} (hg : g ∈ G) (v : Fin 2 → ℤ) :
    nu ρ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = nu ρ v := by
  obtain ⟨a, b, c, hpos, hinv⟩ := exists_invariant_form G
  obtain ⟨ht, hd⟩ := rho_trace_det h3
  have q1 := hinv ρ hρ ![1, 0]
  have q2 := hinv ρ hρ ![0, 1]
  have q3 := hinv ρ hρ ![1, 1]
  have hq := hinv g hg v
  simp only [qf, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add] at q1 q2 q3
  unfold nu
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = x at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = y at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = z at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = w at *
  have H1 : 2 * (a * x + b * z) + a = 0 := by
    have : 2 * (2 * (a * x + b * z) + a) = 0 := by
      linear_combination (2 * w + z) * q1 + z * q2 - z * q3 - 2 * (a * x + b * z) * hd + 2 * a * ht
    linarith
  have H2 : 2 * (b * y + c * w) + c = 0 := by
    have : 2 * (2 * (b * y + c * w) + c) = 0 := by
      linear_combination (2 * x + y) * q2 + y * q1 - y * q3 - 2 * (c * w + b * y) * hd + 2 * c * ht
    linarith
  have H3 : a * y + c * z + b * (x + w + 1) = 0 := by
    have : 2 * (a * y + c * z + b * (x + w + 1)) = 0 := by
      linear_combination (-2 * y - x) * q1 - x * q2 + x * q3 - 2 * (b * x + c * z) * hd + 2 * b * ht
    linarith
  have K1 : a * (w - x) - 2 * b * z = 0 := by linear_combination (-1 : ℤ) * H1 + a * ht
  have K2 : 2 * b * y + c * (w - x) = 0 := by linear_combination H2 - c * ht
  have K3 : c * z + a * y = 0 := by linear_combination H3 - b * ht
  have prop : ∀ p u : Fin 2 → ℤ,
      qf a b c p * (z * u 0 ^ 2 + (w - x) * u 0 * u 1 - y * u 1 ^ 2)
        = qf a b c u * (z * p 0 ^ 2 + (w - x) * p 0 * p 1 - y * p 1 ^ 2) := by
    intro p u
    simp only [qf]
    linear_combination (-(p 0 * p 1 * u 1 ^ 2 - p 1 ^ 2 * u 0 * u 1)) * K2
      + (p 1 ^ 2 * u 0 ^ 2 - p 0 ^ 2 * u 1 ^ 2) * K3
      + (p 0 ^ 2 * u 0 * u 1 - p 0 * p 1 * u 0 ^ 2) * K1
  have h := prop ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) v
  rw [hq] at h
  by_cases hv : v = 0
  · subst hv; simp
  · exact (mul_left_cancel₀ (hpos v hv).ne' h).symm

/-- No slide: for c, e independent mod 2, the orbit of an odd vector cannot contain both a
vector killed by c mod 4 and one killed by c + 2e mod 4. -/
private theorem no_slide (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] {ρ : GL (Fin 2) ℤ} (hρ : ρ ∈ G)
    (h3 : orderOf ρ = 3) (s₀ : Fin 2 → ℤ) (hs₀ : ¬((2 : ℤ) ∣ s₀ 0 ∧ (2 : ℤ) ∣ s₀ 1))
    (c e : Fin 2 → ℤ) (hce : ¬ (2 : ℤ) ∣ c 0 * e 1 - c 1 * e 0) {g g' : GL (Fin 2) ℤ}
    (hg : g ∈ G) (hg' : g' ∈ G)
    (h1 : (4 : ℤ) ∣ c ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀))
    (h2 : (4 : ℤ) ∣ (c 0 + 2 * e 0) * ((g' : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 0
      + (c 1 + 2 * e 1) * ((g' : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) 1) : False := by
  have hν : nu ρ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀)
      = nu ρ ((g' : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) :=
    (nu_invariant G hρ h3 hg s₀).trans (nu_invariant G hρ h3 hg' s₀).symm
  have n1 := not_both_even g s₀ hs₀
  have n2 := not_both_even g' s₀ hs₀
  obtain ⟨ht, -⟩ := rho_trace_det h3
  unfold nu at hν
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = u at *
  generalize (g' : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = u' at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = x at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = y at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = z at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = w at *
  simp only [dotProduct, Fin.sum_univ_two] at h1
  have c0 : ∀ t : ℤ, ((t : ZMod 2) = 0) ↔ (2 : ℤ) ∣ t := fun t =>
    ZMod.intCast_zmod_eq_zero_iff_dvd t 2
  have two : (2 : ZMod 2) = 0 := by decide
  have Z0 : ∀ c0 c1 e0 e1 : ZMod 2, c0 * e1 - c1 * e0 ≠ 0 → ¬(c0 = 0 ∧ c1 = 0) := by decide
  have Z1 : ∀ c0 c1 u0 u1 v0 v1 : ZMod 2, ¬(c0 = 0 ∧ c1 = 0) → c0 * u0 + c1 * u1 = 0 →
      c0 * v0 + c1 * v1 = 0 → ¬(u0 = 0 ∧ u1 = 0) → ¬(v0 = 0 ∧ v1 = 0) → u0 = v0 ∧ u1 = v1 := by
    decide
  have Z2 : ∀ c0 c1 e0 e1 u0 u1 : ZMod 2, c0 * e1 - c1 * e0 ≠ 0 → c0 * u0 + c1 * u1 = 0 →
      ¬(u0 = 0 ∧ u1 = 0) → e0 * u0 + e1 * u1 = 1 := by decide
  have Z3 : ∀ c0 c1 u0 u1 d0 d1 : ZMod 2, c0 * u0 + c1 * u1 = 0 → c0 * d0 + c1 * d1 = 1 →
      ¬(u0 = 0 ∧ u1 = 0) → u0 * d1 + u1 * d0 = 1 := by decide
  have Z4 : ∀ a b : ZMod 2, a + b = 0 → b = 1 → a = 1 := by decide
  have Z5 : ∀ a b : ZMod 2, a + b = -1 → b - a = 1 := by decide
  have hce' : ((c 0 : ℤ) : ZMod 2) * ((e 1 : ℤ) : ZMod 2) - ((c 1 : ℤ) : ZMod 2) * ((e 0 : ℤ) : ZMod 2)
      ≠ 0 := by
    intro h
    apply hce
    rw [← c0]
    push_cast
    exact h
  have E1 : ((c 0 : ℤ) : ZMod 2) * ((u 0 : ℤ) : ZMod 2) + ((c 1 : ℤ) : ZMod 2) * ((u 1 : ℤ) : ZMod 2)
      = 0 := by
    have := (c0 _).mpr (Dvd.dvd.trans (by norm_num : (2 : ℤ) ∣ 4) h1)
    push_cast at this; exact this
  have E2 : ((c 0 : ℤ) : ZMod 2) * ((u' 0 : ℤ) : ZMod 2) + ((c 1 : ℤ) : ZMod 2) * ((u' 1 : ℤ) : ZMod 2)
      = 0 := by
    have := (c0 _).mpr (Dvd.dvd.trans (by norm_num : (2 : ℤ) ∣ 4) h2)
    push_cast at this
    rw [two] at this
    simpa using this
  have U1 : ¬(((u 0 : ℤ) : ZMod 2) = 0 ∧ ((u 1 : ℤ) : ZMod 2) = 0) := by rw [c0, c0]; exact n1
  have U2 : ¬(((u' 0 : ℤ) : ZMod 2) = 0 ∧ ((u' 1 : ℤ) : ZMod 2) = 0) := by rw [c0, c0]; exact n2
  obtain ⟨huu0, huu1⟩ := Z1 _ _ _ _ _ _ (Z0 _ _ _ _ hce') E1 E2 U1 U2
  obtain ⟨d0, hd0⟩ : (2 : ℤ) ∣ u' 0 - u 0 := by rw [← c0]; push_cast; rw [huu0]; ring
  obtain ⟨d1, hd1⟩ : (2 : ℤ) ∣ u' 1 - u 1 := by rw [← c0]; push_cast; rw [huu1]; ring
  have hu0 : u' 0 = u 0 + 2 * d0 := by linarith
  have hu1 : u' 1 = u 1 + 2 * d1 := by linarith
  rw [hu0, hu1] at h2 hν
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  have hsum : c 0 * d0 + c 1 * d1 + (e 0 * u 0 + e 1 * u 1)
      = 2 * (m2 - m1 - (e 0 * d0 + e 1 * d1)) := by
    have : 2 * (c 0 * d0 + c 1 * d1 + (e 0 * u 0 + e 1 * u 1))
        = 2 * (2 * (m2 - m1 - (e 0 * d0 + e 1 * d1))) := by linear_combination hm2 - hm1
    exact mul_left_cancel₀ two_ne_zero this
  have Esum : ((c 0 : ℤ) : ZMod 2) * ((d0 : ℤ) : ZMod 2) + ((c 1 : ℤ) : ZMod 2) * ((d1 : ℤ) : ZMod 2)
      + (((e 0 : ℤ) : ZMod 2) * ((u 0 : ℤ) : ZMod 2) + ((e 1 : ℤ) : ZMod 2) * ((u 1 : ℤ) : ZMod 2))
      = 0 := by
    have := (c0 _).mpr (Dvd.intro _ hsum.symm)
    push_cast at this; exact this
  have Ecd := Z4 _ _ Esum (Z2 _ _ _ _ _ _ hce' E1 U1)
  have Edet := Z3 _ _ _ _ _ _ E1 Ecd U1
  have hδA : (w - x) * (u 0 * d1 + u 1 * d0)
      = 2 * (-(z * u 0 * d0 + z * d0 ^ 2 + (w - x) * d0 * d1 - y * u 1 * d1 - y * d1 ^ 2)) := by
    have : 2 * ((w - x) * (u 0 * d1 + u 1 * d0))
        = 2 * (2 * (-(z * u 0 * d0 + z * d0 ^ 2 + (w - x) * d0 * d1 - y * u 1 * d1 - y * d1 ^ 2))) := by
      linear_combination (-1 : ℤ) * hν
    exact mul_left_cancel₀ two_ne_zero this
  have EδA : (((w : ℤ) : ZMod 2) - ((x : ℤ) : ZMod 2))
      * (((u 0 : ℤ) : ZMod 2) * ((d1 : ℤ) : ZMod 2) + ((u 1 : ℤ) : ZMod 2) * ((d0 : ℤ) : ZMod 2)) = 0 := by
    have := (c0 _).mpr (Dvd.intro _ hδA.symm)
    push_cast at this; exact this
  have Eδ : ((w : ℤ) : ZMod 2) - ((x : ℤ) : ZMod 2) = 1 := by
    apply Z5
    have := congrArg (Int.cast : ℤ → ZMod 2) ht
    push_cast at this; exact this
  rw [Eδ, Edet, mul_one] at EδA
  exact one_ne_zero EδA

private theorem doubled_eq_scale (L : Sublattice) : doubled L = scale 2 L := by
  ext x
  rw [mem_doubled, mem_scale]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, by rw [two_nsmul, two_smul]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, hl, by rw [two_nsmul, two_smul]⟩

private theorem false_of_inMul_odd (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (T T' : Sublattice)
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hsub : spots T ⊆ overlay G T') (hT : InMul p T)
    (hT' : ¬ InMul p T') : False := by
  simp only [InMul, not_forall] at hT'
  obtain ⟨s₀, hs₀, hns⟩ := hT'
  have H := fun c => lines_of_div G T T' (p : ℤ) (by exact_mod_cast hp.ne_zero) hsub hT hs₀ c
  have h3 : (3 : ℤ) ≤ (p : ℤ) := by
    have := hp.two_le
    omega
  exact no_all_lines G p h3 s₀ (coprime_of_not_inMul hp hns) H

/-- The structure of a reduced mimic pair whose first member lies in 2ℤ². -/
private theorem pair_of_reduced_two (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    [hSfin : S.FiniteIndex] [hS'fin : S'.FiniteIndex] (hov : overlay G S = overlay G S')
    (hne : ¬∃ g ∈ G, domain g S = S')
    (hred : ¬∃ p : ℕ, p.Prime ∧ InMul p S ∧ InMul p S') (h2 : InMul 2 S) :
    ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice, domain ρ L = L ∧ IsMimicPair G L S S' := by
  have hself : ∀ U : Sublattice, spots U ⊆ overlay G U := fun U k hk => by
    simp only [overlay, Set.mem_iUnion]
    exact ⟨1, G.one_mem, by rwa [domain_one]⟩
  have hsub : spots S ⊆ overlay G S' := (hself S).trans hov.subset
  have hsub' : spots S' ⊆ overlay G S := (hself S').trans hov.symm.subset
  obtain ⟨ρ₀, hρ₀, h3₀⟩ := order_three_of_mimic G S S' hSfin hS'fin ⟨hov, hne⟩
  have hS'odd : ¬ InMul 2 S' := fun h => hred ⟨2, Nat.prime_two, h2, h⟩
  obtain ⟨s₀, hs₀, hs₀odd⟩ : ∃ s₀ ∈ S', ¬((2 : ℤ) ∣ s₀ 0 ∧ (2 : ℤ) ∣ s₀ 1) := by
    simp only [InMul, not_forall] at hS'odd
    obtain ⟨s₀, hs₀, h⟩ := hS'odd
    exact ⟨s₀, hs₀, by simpa using h⟩
  -- L = S / 2
  have hSL : scale 2 (S.comap (zsmulAddGroupHom 2)) = S :=
    scale_comap (m := 2) (fun v hv => by simpa using h2 v hv)
  generalize hLdef : S.comap (zsmulAddGroupHom 2) = L at hSL
  have hSleL : S ≤ L := fun v hv => by
    rw [← hLdef, AddSubgroup.mem_comap]; exact S.zsmul_mem hv 2
  haveI hLfin : L.FiniteIndex := AddSubgroup.finiteIndex_of_le hSleL
  have hSd : S = doubled L := by rw [doubled_eq_scale, hSL]
  have h2S : ∀ l ∈ L, (2 : ℤ) • l ∈ S := fun l hl => hSL ▸ mem_scale.mpr ⟨l, hl, rfl⟩
  -- L has no common prime factor
  have hLfree : ∀ p : ℕ, p.Prime → ¬ InMul p L := by
    intro p hp hpL
    have hpS : InMul p S := by
      intro v hv
      rw [← hSL] at hv
      obtain ⟨l, hl, rfl⟩ := mem_scale.mp hv
      obtain ⟨h0, h1⟩ := hpL l hl
      exact ⟨by simpa using Dvd.dvd.mul_left h0 2, by simpa using Dvd.dvd.mul_left h1 2⟩
    by_cases hp2 : p = 2
    · subst hp2
      have h4 : ∀ v ∈ S, (4 : ℤ) ∣ v 0 ∧ (4 : ℤ) ∣ v 1 := by
        intro v hv
        rw [← hSL] at hv
        obtain ⟨l, hl, rfl⟩ := mem_scale.mp hv
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpL l hl
        exact ⟨⟨a, by simp [ha]; ring⟩, ⟨b, by simp [hb]; ring⟩⟩
      have H := fun c => lines_of_div G S S' 4 (by norm_num) hsub h4 hs₀ c
      obtain ⟨e, γ, he⟩ := coprime_of_not_inMul Nat.prime_two (s := s₀) (by simpa using hs₀odd)
      have he' : e ⬝ᵥ s₀ + γ * 2 = 1 := by simpa using he
      refine no_all_lines G 4 (by norm_num) s₀ ⟨(e ⬝ᵥ s₀ + 4 * γ) • e, γ ^ 2, ?_⟩ H
      rw [smul_dotProduct, smul_eq_mul]
      linear_combination (e ⬝ᵥ s₀ + γ * 2 + 1) * he'
    · exact false_of_inMul_odd G S S' p hp hp2 hsub hpS (fun h => hred ⟨p, hp, hpS, h⟩)
  obtain ⟨c₀, n, hn0, hcop, hk⟩ := exists_faithful L hLfree
  -- no odd functional vanishes mod 2 on L (the no-slide step)
  have hE : ∀ c : Fin 2 → ℤ, (∀ l ∈ L, (2 : ℤ) ∣ c ⬝ᵥ l) → (2 : ℤ) ∣ c 0 ∧ (2 : ℤ) ∣ c 1 := by
    intro c hc
    by_contra hodd
    obtain ⟨e, hce⟩ : ∃ e : Fin 2 → ℤ, ¬ (2 : ℤ) ∣ c 0 * e 1 - c 1 * e 0 := by
      by_cases h0 : (2 : ℤ) ∣ c 0
      · have h1 : ¬ (2 : ℤ) ∣ c 1 := fun h1 => hodd ⟨h0, h1⟩
        exact ⟨![1, 0], by simpa using h1⟩
      · exact ⟨![0, 1], by simpa using h0⟩
    have spot : ∀ c' : Fin 2 → ℤ, (∀ l ∈ L, (2 : ℤ) ∣ c' ⬝ᵥ l) →
        ∃ g ∈ G, (4 : ℤ) ∣ c' ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀) := by
      intro c' hc'
      have hk4 : (fun i => (c' i : ℚ) / ((4 : ℤ) : ℚ)) ∈ spots S := by
        intro s hs
        rw [← hSL] at hs
        obtain ⟨l, hl, rfl⟩ := mem_scale.mp hs
        obtain ⟨a, ha⟩ := hc' l hl
        refine (div_dot_iff c' _ (by norm_num)).mpr ⟨a, ?_⟩
        rw [dotProduct_smul, ha, smul_eq_mul]
        ring
      obtain ⟨g, hg, h⟩ := dvd_of_spot G S S' (by norm_num) hsub c' hk4
      exact ⟨g, hg, h s₀ hs₀⟩
    obtain ⟨g, hg, h1⟩ := spot c hc
    obtain ⟨g', hg', h2'⟩ := spot (c + (2 : ℤ) • e) (by
      intro l hl
      rw [add_dotProduct, smul_dotProduct]
      exact dvd_add (hc l hl) ⟨e ⬝ᵥ l, by simp⟩)
    refine no_slide G hρ₀ h3₀ s₀ hs₀odd c e hce hg hg' h1 ?_
    simpa [dotProduct, Fin.sum_univ_two] using h2'
  -- n is odd
  have hnodd : ¬ (2 : ℤ) ∣ n := by
    intro hn2
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hE c₀ (fun l hl => hn2.trans ((hk l).mpr hl))
    obtain ⟨a, b, hab⟩ := hcop
    have : (2 : ℤ) ∣ 1 := ⟨a * p + b * q, by rw [← hab, hp, hq]; ring⟩
    omega
  have hcopn : IsCoprime (2 : ℤ) n := Int.prime_two.coprime_iff_not_dvd.mpr hnodd
  have halfL : ∀ v : Fin 2 → ℤ, (2 : ℤ) • v ∈ L → v ∈ L := by
    intro v hv
    rw [← hk] at hv ⊢
    rw [dotProduct_smul, smul_eq_mul] at hv
    exact hcopn.symm.dvd_of_dvd_mul_left hv
  -- 2L = L ∩ 2ℤ²
  have hLL : ∀ v ∈ L, (2 : ℤ) ∣ v 0 → (2 : ℤ) ∣ v 1 → v ∈ S := by
    rintro v hv ⟨a, ha⟩ ⟨b, hb⟩
    have he : (2 : ℤ) • (![a, b] : Fin 2 → ℤ) = v := by
      funext i; fin_cases i <;> simp [ha, hb]
    rw [← he]
    exact h2S _ (halfL _ (by rw [he]; exact hv))
  -- stabiliser criterion
  have stab : ∀ g ∈ G, (∀ l ∈ L, (2 : ℤ) • ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ l) ∈ L) →
      domain g L = L := by
    intro g hg h
    have hle : domain g L ≤ L := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_domain.mp hx
      exact halfL _ (h l hl)
    have h2' : L ≤ domain g⁻¹ L := by
      have := domain_mono g⁻¹ hle
      rwa [← domain_mul, inv_mul_cancel, domain_one] at this
    have h3' := domain_eq_of_le G (G.inv_mem hg) h2'
    have := congrArg (domain g) h3'
    rw [← domain_mul, mul_inv_cancel, domain_one] at this
    exact this.symm
  -- a domain S'' of S' inside L
  have covL : spots L ⊆ ⋃ W ∈ {W : Sublattice | ∃ g ∈ G, W = domain g S'}, spots W := by
    intro k hk'
    have := hsub (spots_anti hSleL hk')
    simp only [overlay, Set.mem_iUnion] at this
    obtain ⟨g, hg, hkg⟩ := this
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨g, hg, rfl⟩, hkg⟩
  obtain ⟨g₀, hg₀, hS''L⟩ : ∃ g₀ ∈ G, domain g₀ S' ≤ L := by
    rcases cover_dichotomy L _ covL with ⟨W, ⟨g₀, hg₀, rfl⟩, hW⟩ | ⟨p, hp, hpL⟩
    · exact ⟨g₀, hg₀, hW⟩
    · exact absurd hpL (hLfree p hp)
  have hov'' : overlay G (domain g₀ S') = overlay G S := by rw [overlay_domain G hg₀, hov]
  have hw₀ : (g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ ∈ domain g₀ S' := mem_domain.mpr ⟨s₀, hs₀, rfl⟩
  have hw₀odd := not_both_even g₀ s₀ hs₀odd
  generalize hS''def : domain g₀ S' = S'' at hS''L hov'' hw₀
  generalize (g₀ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s₀ = w₀ at hw₀ hw₀odd
  -- S = 2L ≤ S''
  have hSS'' : S ≤ S'' := by
    have covS' : spots S' ⊆ ⋃ W ∈ {W : Sublattice | ∃ g ∈ G, W = domain g S}, spots W := by
      intro k hk'
      have := hsub' hk'
      simp only [overlay, Set.mem_iUnion] at this
      obtain ⟨g, hg, hkg⟩ := this
      simp only [Set.mem_iUnion]
      exact ⟨_, ⟨g, hg, rfl⟩, hkg⟩
    obtain ⟨h, hh, hhS⟩ : ∃ h ∈ G, domain h S ≤ S' := by
      rcases cover_dichotomy S' _ covS' with ⟨W, ⟨h, hh, rfl⟩, hW⟩ | ⟨q, hq, hqS'⟩
      · exact ⟨h, hh, hW⟩
      · exfalso
        have hq2 : q ≠ 2 := by rintro rfl; exact hS'odd hqS'
        exact false_of_inMul_odd G S' S q hq hq2 hsub' hqS' (fun hS => hred ⟨q, hq, hS, hqS'⟩)
    have hle : domain (g₀ * h) S ≤ S'' := by
      rw [domain_mul, ← hS''def]; exact domain_mono g₀ hhS
    have hstab : domain (g₀ * h) L = L := by
      apply stab _ (G.mul_mem hg₀ hh)
      intro l hl
      rw [← Matrix.mulVec_smul]
      exact hS''L (hle (mem_domain.mpr ⟨_, h2S l hl, rfl⟩))
    intro v hv
    have : v ∈ domain (g₀ * h) S := by
      rw [hSd, domain_doubled, hstab, ← hSd]; exact hv
    exact hle this
  -- for every functional c', a stabilising g puts S'' in the kernel of c' mod 2
  have hclub : ∀ c' : Fin 2 → ℤ, ∃ g ∈ G, domain g L = L ∧
      ∀ s ∈ S'', (2 : ℤ) ∣ c' ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) := by
    intro c'
    have h2n : (2 * n : ℤ) ≠ 0 := by simpa using hn0
    have hk' : (fun i => ((((2 : ℤ) • c₀ + n • c') i : ℤ) : ℚ) / ((2 * n : ℤ) : ℚ)) ∈ spots S := by
      intro s hs
      rw [← hSL] at hs
      obtain ⟨l, hl, rfl⟩ := mem_scale.mp hs
      obtain ⟨a, ha⟩ := (hk l).mpr hl
      refine (div_dot_iff _ _ h2n).mpr ⟨2 * a + c' ⬝ᵥ l, ?_⟩
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, ha]
      simp only [smul_eq_mul]
      ring
    obtain ⟨g, hg, h⟩ := dvd_of_spot G S S'' h2n ((hself S).trans hov''.symm.subset) _ hk'
    have key : ∀ s ∈ S'', n ∣ c₀ ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) ∧
        (2 : ℤ) ∣ c' ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s) := by
      intro s hs
      obtain ⟨j, hj⟩ := h s hs
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct] at hj
      simp only [smul_eq_mul] at hj
      constructor
      · apply hcopn.symm.dvd_of_dvd_mul_left
        exact ⟨2 * j - c' ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s), by linear_combination hj⟩
      · apply hcopn.dvd_of_dvd_mul_left
        exact ⟨n * j - c₀ ⬝ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ s), by linear_combination hj⟩
    refine ⟨g, hg, ?_, fun s hs => (key s hs).2⟩
    apply stab g hg
    intro l hl
    have := (key _ (hSS'' (h2S l hl))).1
    rw [hk, Matrix.mulVec_smul] at this
    exact this
  -- the stabiliser of L contains an element of order 3
  let H : Subgroup (GL (Fin 2) ℤ) :=
    { carrier := {g | g ∈ G ∧ domain g L = L}
      mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, by rw [domain_mul, hb.2, ha.2]⟩
      one_mem' := ⟨G.one_mem, domain_one L⟩
      inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, by
        have := congrArg (domain a⁻¹) ha.2
        rw [← domain_mul, inv_mul_cancel, domain_one] at this
        exact this.symm⟩ }
  haveI : Finite H := Finite.of_injective (fun x : H => (⟨x.1, x.2.1⟩ : G)) (by
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : G => (z : GL (Fin 2) ℤ)) hxy))
  obtain ⟨ρ, hρH, h3⟩ := order_three_of_mod_two H w₀ hw₀odd (fun c' => by
    obtain ⟨g, hg, hgL, h⟩ := hclub c'
    exact ⟨g, ⟨hg, hgL⟩, h w₀ hw₀⟩)
  -- S'' has index 2 in L
  obtain ⟨g₁, hg₁, -, hg₁E⟩ := hclub ![1, 0]
  have hφ : ∀ v : Fin 2 → ℤ, (![1, 0] : Fin 2 → ℤ) ⬝ᵥ ((g₁ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)
      = (![(g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0, (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1] : Fin 2 → ℤ)
        ⬝ᵥ v := by
    intro v; simp [dotProduct, mulVec, Fin.sum_univ_two]
  generalize hc''def : (![(g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
    (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1] : Fin 2 → ℤ) = c'' at hφ
  have hc''odd : ¬((2 : ℤ) ∣ c'' 0 ∧ (2 : ℤ) ∣ c'' 1) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hu : IsUnit (g₁ : Matrix (Fin 2) (Fin 2) ℤ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp g₁.isUnit
    rw [Matrix.det_fin_two] at hu
    have h00 : (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 2 * a := by rw [← ha, ← hc''def]; rfl
    have h01 : (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 2 * b := by rw [← hb, ← hc''def]; rfl
    rw [h00, h01] at hu
    rcases Int.isUnit_iff.mp hu with h | h
    · have : (2 : ℤ) ∣ 1 := ⟨a * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
        - b * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0, by linear_combination -h⟩
      omega
    · have : (2 : ℤ) ∣ 1 := ⟨b * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
        - a * (g₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, by linear_combination h⟩
      omega
  have hmem : ∀ b ∈ L, (b ∈ S'' ↔ (2 : ℤ) ∣ c'' ⬝ᵥ b) := by
    intro b hb
    constructor
    · intro hbS; rw [← hφ]; exact hg₁E b hbS
    · intro hdiv
      have hw₀c : (2 : ℤ) ∣ c'' ⬝ᵥ w₀ := by rw [← hφ]; exact hg₁E w₀ hw₀
      have c0 : ∀ t : ℤ, ((t : ZMod 2) = 0) ↔ (2 : ℤ) ∣ t := fun t =>
        ZMod.intCast_zmod_eq_zero_iff_dvd t 2
      have Z : ∀ c0 c1 w0 w1 b0 b1 : ZMod 2, ¬(c0 = 0 ∧ c1 = 0) → ¬(w0 = 0 ∧ w1 = 0) →
          c0 * w0 + c1 * w1 = 0 → c0 * b0 + c1 * b1 = 0 →
          (b0 = 0 ∧ b1 = 0) ∨ (b0 = w0 ∧ b1 = w1) := by decide
      have Ew : ((c'' 0 : ℤ) : ZMod 2) * ((w₀ 0 : ℤ) : ZMod 2)
          + ((c'' 1 : ℤ) : ZMod 2) * ((w₀ 1 : ℤ) : ZMod 2) = 0 := by
        have := (c0 _).mpr hw₀c
        simp only [dotProduct, Fin.sum_univ_two] at this
        push_cast at this; exact this
      have Eb : ((c'' 0 : ℤ) : ZMod 2) * ((b 0 : ℤ) : ZMod 2)
          + ((c'' 1 : ℤ) : ZMod 2) * ((b 1 : ℤ) : ZMod 2) = 0 := by
        have := (c0 _).mpr hdiv
        simp only [dotProduct, Fin.sum_univ_two] at this
        push_cast at this; exact this
      rcases Z _ _ _ _ _ _ (by rw [c0, c0]; exact hc''odd) (by rw [c0, c0]; exact hw₀odd) Ew Eb
        with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact hSS'' (hLL b hb ((c0 _).mp h0) ((c0 _).mp h1))
      · have hd : b - w₀ ∈ S'' := by
          apply hSS''
          apply hLL _ (L.sub_mem hb (hS''L hw₀))
          · rw [← c0]; simp only [Pi.sub_apply]; push_cast; rw [h0]; ring
          · rw [← c0]; simp only [Pi.sub_apply]; push_cast; rw [h1]; ring
        have := S''.add_mem hd hw₀
        simpa using this
  have hidx : S''.relIndex L = 2 := by
    obtain ⟨a, haL, hodd⟩ : ∃ a ∈ L, ¬ (2 : ℤ) ∣ c'' ⬝ᵥ a := by
      by_contra hcon
      exact hc''odd (hE c'' (fun l hl => by
        by_contra h
        exact hcon ⟨l, hl, h⟩))
    show (S''.addSubgroupOf L).index = 2
    rw [AddSubgroup.index_eq_two_iff]
    refine ⟨⟨a, haL⟩, fun b => ?_⟩
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add]
    rw [hmem _ (L.add_mem b.2 haL), hmem _ b.2, dotProduct_add]
    generalize c'' ⬝ᵥ (b : Fin 2 → ℤ) = X
    generalize c'' ⬝ᵥ a = Y at hodd
    unfold Xor
    omega
  refine ⟨ρ, hρH.1, h3, L, hρH.2, ⟨1, G.one_mem, by rw [domain_one]; exact hSd⟩,
    g₀⁻¹, G.inv_mem hg₀, S'', hS''L, hidx, ?_⟩
  rw [← hS''def, ← domain_mul, inv_mul_cancel, domain_one]

/-- The structure of a reduced mimic pair. -/
private theorem pair_of_reduced (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (T T' : Sublattice)
    [T.FiniteIndex] [T'.FiniteIndex] (hov : overlay G T = overlay G T')
    (hne : ¬∃ g ∈ G, domain g T = T')
    (hred : ¬∃ p : ℕ, p.Prime ∧ InMul p T ∧ InMul p T') :
    ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice, domain ρ L = L ∧
      (IsMimicPair G L T T' ∨ IsMimicPair G L T' T) := by
  have hself : ∀ U : Sublattice, spots U ⊆ overlay G U := fun U k hk => by
    simp only [overlay, Set.mem_iUnion]
    exact ⟨1, G.one_mem, by rwa [domain_one]⟩
  have hsub : spots T ⊆ overlay G T' := (hself T).trans hov.subset
  have hsub' : spots T' ⊆ overlay G T := (hself T').trans hov.symm.subset
  have hne' : ¬∃ g ∈ G, domain g T' = T := by
    rintro ⟨g, hg, rfl⟩
    exact hne ⟨g⁻¹, G.inv_mem hg, by rw [← domain_mul, inv_mul_cancel, domain_one]⟩
  have hred' : ¬∃ p : ℕ, p.Prime ∧ InMul p T' ∧ InMul p T :=
    fun ⟨p, hp, h1, h2⟩ => hred ⟨p, hp, h2, h1⟩
  have cov : ∀ U V : Sublattice, spots U ⊆ overlay G V →
      spots U ⊆ ⋃ W ∈ {W : Sublattice | ∃ g ∈ G, W = domain g V}, spots W := by
    intro U V h k hk
    have := h hk
    simp only [overlay, Set.mem_iUnion] at this
    obtain ⟨g, hg, hkg⟩ := this
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨g, hg, rfl⟩, hkg⟩
  have first : ∀ p : ℕ, p.Prime → InMul p T → ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice,
      domain ρ L = L ∧ (IsMimicPair G L T T' ∨ IsMimicPair G L T' T) := by
    intro p hp hpT
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨ρ, hρ, h3, L, hL, hpair⟩ := pair_of_reduced_two G T T' hov hne hred hpT
      exact ⟨ρ, hρ, h3, L, hL, Or.inl hpair⟩
    · exact (false_of_inMul_odd G T T' p hp hp2 hsub hpT (fun h => hred ⟨p, hp, hpT, h⟩)).elim
  have second : ∀ q : ℕ, q.Prime → InMul q T' → ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice,
      domain ρ L = L ∧ (IsMimicPair G L T T' ∨ IsMimicPair G L T' T) := by
    intro q hq hqT'
    by_cases hq2 : q = 2
    · subst hq2
      obtain ⟨ρ, hρ, h3, L, hL, hpair⟩ := pair_of_reduced_two G T' T hov.symm hne' hred' hqT'
      exact ⟨ρ, hρ, h3, L, hL, Or.inr hpair⟩
    · exact (false_of_inMul_odd G T' T q hq hq2 hsub' hqT'
        (fun h => hred ⟨q, hq, h, hqT'⟩)).elim
  rcases cover_dichotomy T _ (cov T T' hsub) with ⟨W, ⟨g, hg, rfl⟩, hW⟩ | ⟨p, hp, hpT⟩
  · rcases cover_dichotomy T' _ (cov T' T hsub') with ⟨W, ⟨h, hh, rfl⟩, hW'⟩ | ⟨q, hq, hqT'⟩
    · exfalso
      apply hne
      have h1 : domain (g * h) T ≤ T := by
        rw [domain_mul]; exact (domain_mono g hW').trans hW
      have h2 : T ≤ domain (g * h)⁻¹ T := by
        have := domain_mono (g * h)⁻¹ h1
        rwa [← domain_mul, inv_mul_cancel, domain_one] at this
      have h3 := domain_eq_of_le G (G.inv_mem (G.mul_mem hg hh)) h2
      have h4 : domain (g * h) T = T := by
        have := congrArg (domain (g * h)) h3
        rw [← domain_mul, mul_inv_cancel, domain_one] at this
        exact this.symm
      have h5 : domain g T' = T := by
        refine le_antisymm hW ?_
        calc T = domain g (domain h T) := by rw [← domain_mul, h4]
          _ ≤ domain g T' := domain_mono g hW'
      exact ⟨g⁻¹, G.inv_mem hg, by rw [← h5, ← domain_mul, inv_mul_cancel, domain_one]⟩
    · exact second q hq hqT'
  · exact first p hp hpT

private theorem scale_injective_fun {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (zsmulAddGroupHom m : (Fin 2 → ℤ) →+ (Fin 2 → ℤ)) := by
  intro a b h
  funext i
  have := congrFun h i
  simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hm this

private theorem isMimicPair_scale (G : Subgroup (GL (Fin 2) ℤ)) {m : ℤ} (hm : m ≠ 0)
    {L T T' : Sublattice} (h : IsMimicPair G L T T') :
    IsMimicPair G (scale m L) (scale m T) (scale m T') := by
  obtain ⟨⟨g1, hg1, rfl⟩, g2, hg2, S₀, hle, hidx, rfl⟩ := h
  refine ⟨⟨g1, hg1, ?_⟩, g2, hg2, scale m S₀, AddSubgroup.map_mono hle, ?_, ?_⟩
  · rw [← domain_scale]
    congr 1
    ext x
    simp only [mem_scale, mem_doubled]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [smul_comm]⟩
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [smul_comm]⟩
  · exact (AddSubgroup.relIndex_map_map_of_injective S₀ L (scale_injective_fun hm)).trans hidx
  · rw [domain_scale]

/-- **The mimic theorem.** Two finite-index
superlattices have the same overlay without being G-equivalent if and only if G contains a
3-fold rotation ρ and, for some ρ-invariant sublattice L, one of them is a G-domain of the
doubled cell 2L and the other a G-domain of an index-2 sublattice of L. -/
theorem mimic_iff (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex) :
    (overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S') ↔
      ∃ ρ ∈ G, orderOf ρ = 3 ∧ ∃ L : Sublattice, domain ρ L = L ∧
        (IsMimicPair G L S S' ∨ IsMimicPair G L S' S) := by
  constructor
  · intro h
    obtain ⟨m, T, T', hm, rfl, rfl, hT, hT', hred⟩ := exists_reduced S S'
    obtain ⟨ρ, hρ, h3, L, hL, hpair⟩ := pair_of_reduced G T T' (overlay_of_scale G hm h.1)
      (by rintro ⟨g, hg, hgT⟩; exact h.2 ⟨g, hg, by rw [domain_scale, hgT]⟩) hred
    refine ⟨ρ, hρ, h3, scale m L, by rw [domain_scale, hL], ?_⟩
    rcases hpair with hp | hp
    · exact Or.inl (isMimicPair_scale G hm hp)
    · exact Or.inr (isMimicPair_scale G hm hp)
  · exact mimic_of_pair G S S'

private theorem mulVec_bij (g : GL (Fin 2) ℤ) :
    Function.Bijective (Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) ℤ)).toAddMonoidHom := by
  refine ⟨fun x y h => mulVec_inj g h, fun v => ⟨((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v, ?_⟩⟩
  show (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

private theorem index_domain (g : GL (Fin 2) ℤ) (S : Sublattice) : (domain g S).index = S.index :=
  AddSubgroup.index_map_of_bijective (mulVec_bij g) S

private theorem index_doubled (L : Sublattice) : (doubled L).index = 4 * L.index := by
  have hle : doubled L ≤ L := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := mem_doubled.mp hx
    exact L.nsmul_mem hl 2
  rw [← AddSubgroup.relIndex_mul_index hle]
  by_cases h : L.index = 0
  · simp [h]
  · have : L.FiniteIndex := ⟨h⟩
    have hr : Module.finrank ℤ ↥L = 2 := by
      rw [AddSubgroup.finrank_eq_of_finiteIndex L]; simp
    have := AddSubgroup.relIndex_map_nsmul 2 L
    rw [hr] at this
    rw [doubled, this]; norm_num

/-- F2: indices of a mimic pair. -/
theorem mimicPair_index (G : Subgroup (GL (Fin 2) ℤ)) (L S S' : Sublattice)
    (h : IsMimicPair G L S S') : S.index = 4 * L.index ∧ S'.index = 2 * L.index := by
  obtain ⟨⟨g1, -, rfl⟩, g2, -, S₀, hle, hidx, rfl⟩ := h
  rw [index_domain, index_domain, index_doubled, ← AddSubgroup.relIndex_mul_index hle, hidx]
  exact ⟨rfl, rfl⟩

/-- All G-domains of S. -/
def domains (G : Subgroup (GL (Fin 2) ℤ)) (S : Sublattice) : Set Sublattice :=
  {T | ∃ g ∈ G, T = domain g S}

private theorem index_ratio (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex)
    (h : overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S') :
    S.index = 2 * S'.index ∨ S'.index = 2 * S.index := by
  obtain ⟨ρ, -, -, L, -, hp | hp⟩ := (mimic_iff G S S' hS hS').mp h
  · obtain ⟨h1, h2⟩ := mimicPair_index G L S S' hp
    left; rw [h1, h2]; ring
  · obtain ⟨h1, h2⟩ := mimicPair_index G L S' S hp
    right; rw [h1, h2]; ring

/-- F4: an overlay class that contains a mimic pair is exactly the two G-orbits. -/
theorem overlay_class (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex)
    (h : overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S') :
    {T : Sublattice | T.FiniteIndex ∧ overlay G T = overlay G S} = domains G S ∪ domains G S' := by
  ext T
  simp only [Set.mem_ofPred_eq, Set.mem_union, domains]
  constructor
  · rintro ⟨hT, hov⟩
    by_contra hno
    simp only [not_or, not_exists, not_and] at hno
    have r1 := index_ratio G S T hS hT ⟨hov.symm, fun ⟨g, hg, e⟩ => hno.1 g hg e.symm⟩
    have r2 := index_ratio G S' T hS' hT
      ⟨h.1.symm.trans hov.symm, fun ⟨g, hg, e⟩ => hno.2 g hg e.symm⟩
    have r3 := index_ratio G S S' hS hS' h
    have p1 := hS.index_ne_zero
    have p2 := hS'.index_ne_zero
    have p3 := hT.index_ne_zero
    omega
  · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact ⟨⟨by rw [index_domain]; exact hS.index_ne_zero⟩, overlay_domain G hg S⟩
    · exact ⟨⟨by rw [index_domain]; exact hS'.index_ne_zero⟩, (overlay_domain G hg S').trans h.1.symm⟩

private theorem not_two_mul_dvd {y : ℤ} (hy : y ≠ 0) : ¬ 2 * y ∣ y := by
  rintro ⟨m, hm⟩
  have h : y * (1 - 2 * m) = 0 := by linear_combination hm
  rcases mul_eq_zero.mp h with h | h
  · exact hy h
  · omega

/-- Duality: a vector outside a sublattice T is detected by a spot of T. -/
private theorem exists_spot (T : Sublattice) {v : Fin 2 → ℤ} (hv : v ∉ T) :
    ∃ k ∈ spots T, ¬ ∃ n : ℤ, k ⬝ᵥ (fun i => (v i : ℚ)) = n := by
  have key : ∀ (c : Fin 2 → ℤ) (n : ℤ), n ≠ 0 → (∀ t ∈ T, n ∣ c ⬝ᵥ t) → ¬ n ∣ c ⬝ᵥ v →
      ∃ k ∈ spots T, ¬ ∃ m : ℤ, k ⬝ᵥ (fun i => (v i : ℚ)) = m :=
    fun c n hn hT hv' => ⟨fun i => (c i : ℚ) / n, fun t ht => (div_dot_iff c t hn).mpr (hT t ht),
      fun h => hv' ((div_dot_iff c v hn).mp h)⟩
  obtain ⟨a, haP, ha⟩ := int_subgroup_gen (T.map (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0))
  obtain ⟨w, hw, hwa⟩ := AddSubgroup.mem_map.mp haP
  have hwa' : w 0 = a := hwa
  have ha' : ∀ t ∈ T, a ∣ t 0 := fun t ht => ha _ (AddSubgroup.mem_map.mpr ⟨t, ht, rfl⟩)
  obtain ⟨d, hdK, hd⟩ := int_subgroup_gen (T.comap (AddMonoidHom.single (fun _ : Fin 2 => ℤ) 1))
  have hdS : (Pi.single 1 d : Fin 2 → ℤ) ∈ T := hdK
  have hd' : ∀ y : ℤ, (Pi.single 1 y : Fin 2 → ℤ) ∈ T → d ∣ y := fun y hy => hd y hy
  have hsingle : ∀ y : ℤ, d ∣ y → (Pi.single 1 y : Fin 2 → ℤ) ∈ T := by
    rintro y ⟨m, rfl⟩
    have e : (Pi.single 1 (d * m) : Fin 2 → ℤ) = m • Pi.single 1 d := by
      funext i; fin_cases i <;> simp [mul_comm]
    rw [e]; exact T.zsmul_mem hdS m
  have hstr : ∀ t ∈ T, ∀ j : ℤ, t 0 = j * a → d ∣ t 1 - j * w 1 := by
    intro t ht j hj
    apply hd'
    have heq : t - j • w = Pi.single 1 (t 1 - j * w 1) := by
      funext i; fin_cases i
      · simp [hwa', hj]
      · simp
    rw [← heq]; exact T.sub_mem ht (T.zsmul_mem hw j)
  by_cases hav : a ∣ v 0
  · obtain ⟨q, hq⟩ := hav
    have hny : ¬ d ∣ v 1 - q * w 1 := by
      intro hdy
      apply hv
      have heq : v = q • w + Pi.single 1 (v 1 - q * w 1) := by
        funext i; fin_cases i
        · simp [hwa', hq, mul_comm]
        · simp
      rw [heq]; exact T.add_mem (T.zsmul_mem hw q) (hsingle _ hdy)
    obtain ⟨d', hd'0, hd'T, hd'y⟩ : ∃ d' : ℤ, d' ≠ 0 ∧ (∀ x : ℤ, d ∣ x → d' ∣ x) ∧
        ¬ d' ∣ v 1 - q * w 1 := by
      by_cases hd0 : d = 0
      · have hy0 : v 1 - q * w 1 ≠ 0 := fun h => hny (h ▸ dvd_zero d)
        refine ⟨2 * (v 1 - q * w 1), mul_ne_zero two_ne_zero hy0, fun x hx => ?_,
          not_two_mul_dvd hy0⟩
        rw [hd0, zero_dvd_iff] at hx; rw [hx]; exact dvd_zero _
      · exact ⟨d, hd0, fun x hx => hx, hny⟩
    by_cases ha0 : a = 0
    · have hw1 : d ∣ w 1 := by
        have := hstr w hw 0 (by rw [hwa', ha0]; ring); simpa using this
      refine key ![0, 1] d' hd'0 (fun t ht => ?_) ?_
      · have ht0 : t 0 = 0 := by
          have := ha' t ht; rw [ha0, zero_dvd_iff] at this; exact this
        have : d ∣ t 1 := by have := hstr t ht 0 (by rw [ht0]; ring); simpa using this
        simpa [dotProduct, Fin.sum_univ_two] using hd'T _ this
      · intro hdv
        simp [dotProduct, Fin.sum_univ_two] at hdv
        exact hd'y (dvd_sub hdv (Dvd.dvd.mul_left (hd'T _ hw1) q))
    · refine key ![-w 1, a] (a * d') (mul_ne_zero ha0 hd'0) (fun t ht => ?_) ?_
      · obtain ⟨j, hj⟩ := ha' t ht
        have := hd'T _ (hstr t ht j (by rw [hj]; ring))
        have e : (![-w 1, a] : Fin 2 → ℤ) ⬝ᵥ t = a * (t 1 - j * w 1) := by
          simp [dotProduct, Fin.sum_univ_two, hj]; ring
        rw [e]; exact mul_dvd_mul_left a this
      · have e : (![-w 1, a] : Fin 2 → ℤ) ⬝ᵥ v = a * (v 1 - q * w 1) := by
          simp [dotProduct, Fin.sum_univ_two, hq]; ring
        rw [e]; intro h; exact hd'y ((mul_dvd_mul_iff_left ha0).mp h)
  · obtain ⟨c, hc0, hcT, hcv⟩ : ∃ c : ℤ, c ≠ 0 ∧ (∀ t ∈ T, c ∣ t 0) ∧ ¬ c ∣ v 0 := by
      by_cases ha0 : a = 0
      · have hv0 : v 0 ≠ 0 := fun h => hav (h ▸ dvd_zero a)
        refine ⟨2 * v 0, mul_ne_zero two_ne_zero hv0, fun t ht => ?_, not_two_mul_dvd hv0⟩
        have := ha' t ht; rw [ha0, zero_dvd_iff] at this; rw [this]; exact dvd_zero _
      · exact ⟨a, ha0, ha', hav⟩
    exact key ![1, 0] c hc0 (fun t ht => by simpa [dotProduct, Fin.sum_univ_two] using hcT t ht)
      (by simpa [dotProduct, Fin.sum_univ_two] using hcv)

private theorem le_of_spots_subset {S T : Sublattice} (h : spots T ⊆ spots S) : S ≤ T := by
  intro v hvS
  by_contra hv
  obtain ⟨k, hk, hkv⟩ := exists_spot T hv
  exact hkv (h hk v hvS)

private theorem not_inMul_of_cyclic (S : Sublattice) (hc : IsAddCyclic ((Fin 2 → ℤ) ⧸ S))
    (p : ℕ) (hp : p.Prime) : ¬ InMul p S := by
  intro hpS
  obtain ⟨g, hg⟩ := hc.exists_generator
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective g
  have hcoef : ∀ v : Fin 2 → ℤ, ∃ j : ℤ, v - j • g' ∈ S := by
    intro v
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (QuotientAddGroup.mk v))
    refine ⟨j, ?_⟩
    have e : (QuotientAddGroup.mk (j • g') : (Fin 2 → ℤ) ⧸ S) = QuotientAddGroup.mk v := by
      rw [QuotientAddGroup.mk_zsmul]; exact hj
    rw [QuotientAddGroup.eq] at e
    simpa [neg_add_eq_sub] using e
  obtain ⟨j0, h0⟩ := hcoef (Pi.single 0 1)
  obtain ⟨j1, h1⟩ := hcoef (Pi.single 1 1)
  obtain ⟨⟨a0, X0⟩, ⟨a1, X1⟩⟩ := hpS _ h0
  obtain ⟨⟨b0, Y0⟩, ⟨b1, Y1⟩⟩ := hpS _ h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, ne_eq, one_ne_zero,
    zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, Fin.isValue] at X0 X1 Y0 Y1
  have hp1 : (p : ℤ) ∣ 1 := ⟨j0 * g' 0 * b1 + a0 * j1 * g' 1 + p * a0 * b1 - j0 * g' 1 * b0
      - a1 * j1 * g' 0 - p * a1 * b0, by
    linear_combination (j1 * g' 1 + p * b1) * X0 + Y1 - (j1 * g' 0 + p * b0) * X1⟩
  have : p ∣ 1 := by exact_mod_cast hp1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- F5 (H1): a cyclic pattern of finite index is not the union of the spots of other lattices. -/
theorem cyclic_not_imitated (S : Sublattice) (hS : S.FiniteIndex)
    (hc : IsAddCyclic ((Fin 2 → ℤ) ⧸ S)) (𝒯 : Set Sublattice)
    (h : spots S = ⋃ T ∈ 𝒯, spots T) : S ∈ 𝒯 := by
  rcases cover_dichotomy S 𝒯 h.subset with ⟨T, hT, hTS⟩ | ⟨p, hp, hpS⟩
  · have hsub : spots T ⊆ spots S := by
      rw [h]; intro k hk; exact Set.mem_biUnion hT hk
    rwa [← le_antisymm hTS (le_of_spots_subset hsub)]
  · exact absurd hpS (not_inMul_of_cyclic S hc p hp)

/-- A rational functional, written with integer numerators over a common denominator. -/
private theorem exists_common_den (k : Fin 2 → ℚ) :
    ∃ (c : Fin 2 → ℤ) (q : ℕ), q ≠ 0 ∧ ∀ i, (c i : ℚ) = k i * q := by
  refine ⟨![(k 0).num * (k 1).den, (k 1).num * (k 0).den], (k 0).den * (k 1).den,
    Nat.mul_ne_zero (k 0).den_nz (k 1).den_nz, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Fin.isValue]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Fin.isValue]
    push_cast
    rw [← Rat.mul_den_eq_num]; ring

/-- F5 (H1b): a non-cyclic pattern is the union of the spots of the strictly larger lattices. -/
theorem noncyclic_imitated (S : Sublattice) (hc : ¬ IsAddCyclic ((Fin 2 → ℤ) ⧸ S)) :
    spots S = ⋃ T ∈ {T : Sublattice | S < T}, spots T := by
  apply Set.Subset.antisymm
  · intro k hk
    obtain ⟨c, q, hq, hc'⟩ := exists_common_den k
    let φ : (Fin 2 → ℤ) →+ ZMod q :=
      AddMonoidHom.mk' (fun v => ((c ⬝ᵥ v : ℤ) : ZMod q)) (by intro x y; simp [dotProduct_add])
    have hφ : ∀ v, v ∈ φ.ker ↔ ∃ n : ℤ, k ⬝ᵥ (fun i => (v i : ℚ)) = n := by
      intro v
      have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq
      have e : ((c ⬝ᵥ v : ℤ) : ℚ) = q * (k ⬝ᵥ fun i => (v i : ℚ)) := by
        simp only [dotProduct, Fin.sum_univ_two]; push_cast; rw [hc', hc']; ring
      rw [AddMonoidHom.mem_ker]
      change ((c ⬝ᵥ v : ℤ) : ZMod q) = 0 ↔ _
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        apply mul_left_cancel₀ hqq
        rw [← e, hm]; push_cast; ring
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have : ((c ⬝ᵥ v : ℤ) : ℚ) = ((q * n : ℤ) : ℚ) := by rw [e, hn]; push_cast; ring
        exact_mod_cast this
    have hSK : S ≤ φ.ker := fun v hv => (hφ v).mpr (hk v hv)
    have hne : S ≠ φ.ker := by
      rintro rfl
      exact hc (isAddCyclic_of_injective (QuotientAddGroup.kerLift φ)
        (QuotientAddGroup.kerLift_injective φ))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨φ.ker, lt_of_le_of_ne hSK hne, fun v hv => (hφ v).mp hv⟩
  · simp only [Set.iUnion_subset_iff]
    intro T hT
    exact spots_anti hT.le

/-- F5 (overlay form): a cyclic G-invariant pattern has no other lattice with its overlay. -/
theorem cyclic_invariant_not_imitated (G : Subgroup (GL (Fin 2) ℤ)) (S S' : Sublattice)
    (hS : S.FiniteIndex) (hc : IsAddCyclic ((Fin 2 → ℤ) ⧸ S))
    (hinv : ∀ g ∈ G, domain g S = S) (h : overlay G S' = overlay G S) :
    S' = S := by
  have hsp : spots S = ⋃ T ∈ domains G S', spots T := by
    ext k
    simp only [Set.mem_iUnion, domains, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hk
      have hk' : k ∈ overlay G S' := by
        rw [h]; simp only [overlay, Set.mem_iUnion]; exact ⟨1, G.one_mem, by rwa [domain_one]⟩
      simp only [overlay, Set.mem_iUnion] at hk'
      obtain ⟨g, hg, hkg⟩ := hk'
      exact ⟨_, ⟨g, hg, rfl⟩, hkg⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, hk⟩
      have hk' : k ∈ overlay G S := by
        rw [← h]; simp only [overlay, Set.mem_iUnion]; exact ⟨g, hg, hk⟩
      simp only [overlay, Set.mem_iUnion] at hk'
      obtain ⟨g', hg', hkg⟩ := hk'
      rwa [hinv g' hg'] at hkg
  obtain ⟨g, hg, hgS⟩ := cyclic_not_imitated S hS hc _ hsp
  have e := congrArg (domain g⁻¹) hgS
  rw [← domain_mul, inv_mul_cancel, domain_one, hinv g⁻¹ (G.inv_mem hg)] at e
  exact e.symm

/-- F5 (uses `mimic_iff`): invariance under the 3-fold rotations of G is enough. -/
theorem cyclic_rot_invariant_not_imitated (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex) (hc : IsAddCyclic ((Fin 2 → ℤ) ⧸ S))
    (hrot : ∀ g ∈ G, orderOf g = 3 → domain g S = S) (h : overlay G S' = overlay G S) :
    ∃ g ∈ G, domain g S' = S := by
  by_contra hne
  obtain ⟨ρ, hρ, h3, L, hL, hp | hp⟩ := (mimic_iff G S' S hS' hS).mp ⟨h, hne⟩
  · obtain ⟨-, g, hg, S₀, -, hidx, rfl⟩ := hp
    have h3' : orderOf (g * ρ * g⁻¹) = 3 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact h3
    have e := hrot _ (G.mul_mem (G.mul_mem hg hρ) (G.inv_mem hg)) h3'
    rw [← domain_mul, inv_mul_cancel_right, domain_mul] at e
    have e' := congrArg (domain g⁻¹) e
    rw [← domain_mul, ← domain_mul g⁻¹ g, inv_mul_cancel, domain_one, domain_one] at e'
    exact not_invariant ρ h3 L S₀ hL hidx e'
  · obtain ⟨⟨g, -, rfl⟩, -⟩ := hp
    apply not_inMul_of_cyclic _ hc 2 Nat.prime_two
    intro v hv
    rw [domain_doubled] at hv
    obtain ⟨l, -, rfl⟩ := mem_doubled.mp hv
    exact ⟨⟨l 0, by simp⟩, ⟨l 1, by simp⟩⟩

/-- `decomp` inside a sublattice: two vectors of L that are minimal in L, not ± each other,
span L. -/
private theorem decompL {a b c m : ℤ} (hm : 0 < m) (L : Sublattice)
    (hmin : ∀ v ∈ L, v ≠ 0 → m ≤ qf a b c v) {x y : Fin 2 → ℤ} (hxL : x ∈ L) (hyL : y ∈ L)
    (hx : qf a b c x = m) (hy : qf a b c y = m) (h1 : x ≠ y) (h2 : x ≠ -y)
    (z : Fin 2 → ℤ) (hz : z ∈ L) : ∃ a₀ b₀ : ℤ, z = a₀ • x + b₀ • y := by
  have hB : -m ≤ 2 * bf a b c x y ∧ 2 * bf a b c x y ≤ m := by
    have hp : x + y ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
    have hq : x - y ≠ 0 := sub_ne_zero.mpr h1
    have e1 := hmin _ (L.add_mem hxL hyL) hp
    have e2 := hmin _ (L.sub_mem hxL hyL) hq
    have f1 : qf a b c (x + y) = qf a b c x + 2 * bf a b c x y + qf a b c y := by
      simp [qf, bf]; ring
    have f2 : qf a b c (x - y) = qf a b c x - 2 * bf a b c x y + qf a b c y := by
      simp [qf, bf]; ring
    constructor <;> linarith
  obtain ⟨hB1, hB2⟩ := hB
  have hlag : (a * c - b * b) * (x 0 * y 1 - x 1 * y 0) ^ 2
      = qf a b c x * qf a b c y - bf a b c x y ^ 2 := by
    simp [qf, bf]; ring
  have hD : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    intro h0
    rw [h0, hx, hy] at hlag
    nlinarith
  obtain ⟨a₀, α', hα, hα'⟩ := balanced (z 0 * y 1 - z 1 * y 0) _ hD
  obtain ⟨b₀, β', hβ, hβ'⟩ := balanced (x 0 * z 1 - x 1 * z 0) _ hD
  refine ⟨a₀, b₀, ?_⟩
  by_contra hne
  have hv0 : z - (a₀ • x + b₀ • y) ≠ 0 := sub_ne_zero.mpr hne
  have hvL : z - (a₀ • x + b₀ • y) ∈ L :=
    L.sub_mem hz (L.add_mem (L.zsmul_mem hxL a₀) (L.zsmul_mem hyL b₀))
  have hDv : (x 0 * y 1 - x 1 * y 0) • (z - (a₀ • x + b₀ • y)) = α' • x + β' • y := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      linear_combination x 0 * hα + y 0 * hβ
    · simp only [Fin.mk_one, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      linear_combination x 1 * hα + y 1 * hβ
  have hqv := congrArg (qf a b c) hDv
  rw [qf_smul, qf_comb, hx, hy] at hqv
  have hmv := hmin _ hvL hv0
  set D := x 0 * y 1 - x 1 * y 0 with hDdef
  set B := bf a b c x y with hBdef
  have k1 : |2 * α'| ≤ |D| := sq_le_sq.mp (by nlinarith)
  have k2 : |2 * β'| ≤ |D| := sq_le_sq.mp (by nlinarith)
  have k3 : |2 * B| ≤ m := abs_le.mpr ⟨hB1, hB2⟩
  have k4 : (2 * α') * (2 * β') * (2 * B) ≤ |D| * |D| * m :=
    calc (2 * α') * (2 * β') * (2 * B) ≤ |(2 * α') * (2 * β') * (2 * B)| := le_abs_self _
      _ = |2 * α'| * |2 * β'| * |2 * B| := by rw [abs_mul, abs_mul]
      _ ≤ |D| * |D| * m := by gcongr
  have k5 : |D| * |D| = D ^ 2 := by rw [abs_mul_abs_self]; ring
  rw [k5] at k4
  have hD2 : 0 < D ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmv hD2.le, mul_le_mul_of_nonneg_right hα' hm.le,
    mul_le_mul_of_nonneg_right hβ' hm.le, mul_pos hD2 hm]

/-- A nonzero sublattice has a vector of minimal positive form value. -/
private theorem exists_minL (a b c : ℤ) (hpos : ∀ v : Fin 2 → ℤ, v ≠ 0 → 0 < qf a b c v)
    (L : Sublattice) (hL : L ≠ ⊥) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → qf a b c x ≤ qf a b c v := by
  classical
  obtain ⟨⟨v₀, hv₀⟩, hv₀0'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hL
  have hv₀0 : v₀ ≠ 0 := fun h => hv₀0' (Subtype.ext h)
  have hne : ∃ n : ℕ, ∃ v ∈ L, v ≠ 0 ∧ (qf a b c v).toNat = n := ⟨_, v₀, hv₀, hv₀0, rfl⟩
  obtain ⟨x, hxL, hx0, hxn⟩ := Nat.find_spec hne
  refine ⟨x, hxL, hx0, fun v hv hv0 => ?_⟩
  have h3 := Nat.find_min' hne ⟨v, hv, hv0, rfl⟩
  have h1 := hpos x hx0
  have h2 := hpos v hv0
  omega

/-- A ρ-invariant sublattice is spanned by a minimal vector x and ρx. -/
private theorem span_rot (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) {A B C : ℤ}
    (hpos : ∀ v : Fin 2 → ℤ, v ≠ 0 → 0 < qf A B C v)
    (hinv : ∀ v, qf A B C ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = qf A B C v)
    (L : Sublattice) (hL : domain ρ L = L) {x : Fin 2 → ℤ} (hxL : x ∈ L) (hx0 : x ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → qf A B C x ≤ qf A B C v) (z : Fin 2 → ℤ) (hz : z ∈ L) :
    ∃ α β : ℤ, z = α • x + β • ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x) := by
  have hyL : (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x ∈ L := by
    rw [← hL]; exact mem_domain.mpr ⟨x, hxL, rfl⟩
  have hr := rot3_vec ρ h3 x
  refine decompL (hpos x hx0) L hmin hxL hyL rfl (hinv x) ?_ ?_ z hz
  · intro h
    rw [← h, ← h] at hr
    apply hx0
    funext i
    have := congrFun hr i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    simp only [Pi.zero_apply]
    omega
  · intro h
    have h' : (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x = -x := neg_eq_iff_eq_neg.mp h.symm
    rw [h', Matrix.mulVec_neg, h', neg_neg] at hr
    apply hx0
    rw [← hr]; abel

private theorem mulVecLin_injective {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) :
    Function.Injective (Matrix.mulVecLin M) := by
  intro x y hxy
  have h := congrArg (Matrix.mulVec M.adjugate) hxy
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact smul_right_injective (Fin 2 → ℤ) hM h

/-- The index of the image of an integer matrix with nonzero determinant is |det|. -/
private theorem index_map_matrix (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det ≠ 0) :
    ((⊤ : Sublattice).map (Matrix.mulVecLin M).toAddMonoidHom).index = M.det.natAbs := by
  set H := (⊤ : Sublattice).map (Matrix.mulVecLin M).toAddMonoidHom with hH
  let g : (Fin 2 → ℤ) →+ ↥(AddSubgroup.toIntSubmodule H) :=
    { toFun := fun v => ⟨M *ᵥ v, AddSubgroup.mem_map.mpr ⟨v, trivial, rfl⟩⟩
      map_zero' := by ext1; simp
      map_add' := by intro x y; ext1; simp [Matrix.mulVec_add] }
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => mulVecLin_injective hM (congrArg Subtype.val h), ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨v, -, rfl⟩ := AddSubgroup.mem_map.mp hw
    exact ⟨v, rfl⟩
  have h := Submodule.natAbs_det_equiv (AddSubgroup.toIntSubmodule H) (AddEquiv.ofBijective g hg)
  have hlin : (AddSubgroup.toIntSubmodule H).subtype ∘ₗ
      ((AddEquiv.ofBijective g hg : (Fin 2 → ℤ) →+ _)).toIntLinearMap = Matrix.toLin' M := by
    apply LinearMap.ext; intro v; rfl
  rw [hlin, LinearMap.det_toLin'] at h
  exact h.symm

/-- F1: a ρ-invariant sublattice is principal, L = (a + bρ)ℤ², of index a² − ab + b². -/
theorem invariant_eq_principal (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (L : Sublattice)
    (hL : domain ρ L = L) :
    ∃ a b : ℤ,
      L = (⊤ : Sublattice).map (Matrix.mulVecLin
            (a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • (ρ : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom ∧
        (L.index : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  by_cases hL0 : L = ⊥
  · subst hL0
    refine ⟨0, 0, ?_, ?_⟩
    · ext v
      simp [AddSubgroup.mem_map, eq_comm]
    · rw [AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite]; simp
  have hfin : IsOfFinOrder ρ := orderOf_pos_iff.mp (by rw [h3]; norm_num)
  have : Finite (Subgroup.zpowers ρ) := hfin.finite_zpowers
  obtain ⟨A, B, C, hpos, hinvG⟩ := exists_invariant_form (Subgroup.zpowers ρ)
  have hinv : ∀ v, qf A B C ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = qf A B C v :=
    hinvG ρ (Subgroup.mem_zpowers ρ)
  obtain ⟨e, he0, hemin⟩ := exists_min A B C hpos
  have hTop : domain ρ ⊤ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    exact mem_domain.mpr ⟨((ρ⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v,
      AddSubgroup.mem_top _, by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]⟩
  have spanZ := span_rot ρ h3 hpos hinv ⊤ hTop
    (AddSubgroup.mem_top e) he0 (fun v _ hv => hemin v hv)
  obtain ⟨x, hxL, hx0, hxmin⟩ := exists_minL A B C hpos L hL0
  have spanL := span_rot ρ h3 hpos hinv L hL hxL hx0 hxmin
  obtain ⟨a, b, hx⟩ := spanZ x (AddSubgroup.mem_top x)
  set R := (ρ : Matrix (Fin 2) (Fin 2) ℤ) with hR
  set M := a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • R with hMdef
  have hMv : ∀ v, M *ᵥ v = a • v + b • (R *ᵥ v) := by
    intro v; rw [hMdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hMe : M *ᵥ e = x := by rw [hMv, hx]
  have hMρe : M *ᵥ (R *ᵥ e) = R *ᵥ x := by
    rw [hMv, hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hρxL : R *ᵥ x ∈ L := by rw [← hL]; exact mem_domain.mpr ⟨x, hxL, rfl⟩
  have hLeq : L = (⊤ : Sublattice).map (Matrix.mulVecLin M).toAddMonoidHom := by
    ext z
    rw [AddSubgroup.mem_map]
    constructor
    · intro hz
      obtain ⟨α, β, rfl⟩ := spanL z hz
      refine ⟨α • e + β • (R *ᵥ e), AddSubgroup.mem_top _, ?_⟩
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, hMe, hMρe]
    · rintro ⟨v, -, rfl⟩
      obtain ⟨α, β, rfl⟩ := spanZ v (AddSubgroup.mem_top v)
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, hMe, hMρe]
      exact L.add_mem (L.zsmul_mem hxL α) (L.zsmul_mem hρxL β)
  obtain ⟨ht, hd⟩ := rho_trace_det h3
  have hdet : M.det = a ^ 2 - a * b + b ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [hMdef, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, zero_add]
    linear_combination (a * b) * ht + b ^ 2 * hd
  have hab : a ^ 2 - a * b + b ^ 2 ≠ 0 := by
    intro h0
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).mp hb2
    have ha2 : a ^ 2 = 0 := by rw [hb] at h0; linarith
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp ha2
    apply hx0
    rw [hx, ha, hb, zero_smul, zero_smul, add_zero]
  refine ⟨a, b, hLeq, ?_⟩
  rw [hLeq, index_map_matrix M (hdet ▸ hab), hdet, Int.natCast_natAbs, abs_of_nonneg]
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

/-- F2, the form a reader uses: the two members of a mimic pair have indices 4n and 2n,
n = a² − ab + b². -/
theorem mimic_index (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex)
    (h : overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S') :
    ∃ a b : ℤ,
      ((S.index : ℤ) = 4 * (a ^ 2 - a * b + b ^ 2) ∧ (S'.index : ℤ) = 2 * (a ^ 2 - a * b + b ^ 2)) ∨
      ((S'.index : ℤ) = 4 * (a ^ 2 - a * b + b ^ 2) ∧ (S.index : ℤ) = 2 * (a ^ 2 - a * b + b ^ 2)) := by
  obtain ⟨ρ, -, h3, L, hL, hp⟩ := (mimic_iff G S S' hS hS').mp h
  obtain ⟨a, b, -, hidx⟩ := invariant_eq_principal ρ h3 L hL
  refine ⟨a, b, ?_⟩
  rcases hp with hp | hp
  · obtain ⟨h1, h2⟩ := mimicPair_index G L S S' hp
    exact Or.inl ⟨by rw [h1]; push_cast; rw [hidx], by rw [h2]; push_cast; rw [hidx]⟩
  · obtain ⟨h1, h2⟩ := mimicPair_index G L S' S hp
    exact Or.inr ⟨by rw [h1]; push_cast; rw [hidx], by rw [h2]; push_cast; rw [hidx]⟩

/-- An element of G of determinant 1 commutes with the 3-fold rotation (it preserves ν and the
orientation). -/
private theorem commute_of_det_one (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] {ρ : GL (Fin 2) ℤ}
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) {g : GL (Fin 2) ℤ} (hg : g ∈ G)
    (hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    (ρ : Matrix (Fin 2) (Fin 2) ℤ) * g = g * ρ := by
  have h0 := nu_invariant G hρ h3 hg ![1, 0]
  have h1 := nu_invariant G hρ h3 hg ![0, 1]
  have h2 := nu_invariant G hρ h3 hg ![1, 1]
  rw [Matrix.det_fin_two] at hdet
  simp only [nu, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add, one_pow, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Fin.isValue] at h0 h1 h2
  generalize (g : Matrix (Fin 2) (Fin 2) ℤ) = A at *
  generalize (ρ : Matrix (Fin 2) (Fin 2) ℤ) = B at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have : 2 * (B 0 0 * A 0 0 + B 0 1 * A 1 0 - (A 0 0 * B 0 0 + A 0 1 * B 1 0)) = 0 := by
      linear_combination (A 0 0 + 2 * A 0 1) * h0 + A 0 0 * h1 - A 0 0 * h2
        + (A 0 0 * B 1 1 - A 0 0 * B 0 0 - 2 * A 1 0 * B 0 1) * hdet
    linarith
  · have : 2 * (B 0 0 * A 0 1 + B 0 1 * A 1 1 - (A 0 0 * B 0 1 + A 0 1 * B 1 1)) = 0 := by
      linear_combination (-A 0 1) * h0 + (-2 * A 0 0 - A 0 1) * h1 + A 0 1 * h2
        + (A 0 1 * B 1 1 - A 0 1 * B 0 0 - 2 * A 1 1 * B 0 1) * hdet
    linarith
  · have : 2 * (B 1 0 * A 0 0 + B 1 1 * A 1 0 - (A 1 0 * B 0 0 + A 1 1 * B 1 0)) = 0 := by
      linear_combination (A 1 0 + 2 * A 1 1) * h0 + A 1 0 * h1 - A 1 0 * h2
        + (-2 * A 0 0 * B 1 0 - A 1 0 * B 1 1 + A 1 0 * B 0 0) * hdet
    linarith
  · have : 2 * (B 1 0 * A 0 1 + B 1 1 * A 1 1 - (A 1 0 * B 0 1 + A 1 1 * B 1 1)) = 0 := by
      linear_combination (-A 1 1) * h0 + (-2 * A 1 0 - A 1 1) * h1 + A 1 1 * h2
        + (-2 * A 0 1 * B 1 0 - A 1 1 * B 1 1 + A 1 1 * B 0 0) * hdet
    linarith

/-- F3 (i): every element of G of determinant 1 maps a ρ-invariant L to itself. -/
theorem domain_eq_of_det_one (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) (L : Sublattice) (hL : domain ρ L = L)
    (g : GL (Fin 2) ℤ) (hg : g ∈ G) (hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    domain g L = L := by
  have hc := commute_of_det_one G hρ h3 hg hdet
  obtain ⟨a, b, hLeq, -⟩ := invariant_eq_principal ρ h3 L hL
  set M := a • (1 : Matrix (Fin 2) (Fin 2) ℤ) + b • (ρ : Matrix (Fin 2) (Fin 2) ℤ) with hM
  have hgM : (g : Matrix (Fin 2) (Fin 2) ℤ) * M = M * g := by
    rw [hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hc]
  rw [hLeq]
  apply domain_eq_of_le G hg
  intro x hx
  obtain ⟨v, -, rfl⟩ := AddSubgroup.mem_map.mp hx
  refine mem_domain.mpr ⟨M *ᵥ (((g⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v),
    AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.mem_top _, rfl⟩, ?_⟩
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
  rw [Matrix.mulVec_mulVec, hgM, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

private theorem det_pm (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ).det = -1 :=
  Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)

private theorem doubled_injective {L L' : Sublattice} (h : doubled L = doubled L') : L = L' :=
  le_antisymm (le_of_doubled_le h.le) (le_of_doubled_le h.ge)

/-- If h ∈ G moves L, every element of G maps L to L or to hL. -/
private theorem orbit_two (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) (L : Sublattice) (hL : domain ρ L = L)
    {h : GL (Fin 2) ℤ} (hh : h ∈ G) (hmove : domain h L ≠ L) {g : GL (Fin 2) ℤ} (hg : g ∈ G) :
    domain g L = L ∨ domain g L = domain h L := by
  rcases det_pm g with hg1 | hg1
  · exact Or.inl (domain_eq_of_det_one G ρ hρ h3 L hL g hg hg1)
  · right
    rcases det_pm h with hh1 | hh1
    · exact absurd (domain_eq_of_det_one G ρ hρ h3 L hL h hh hh1) hmove
    · have e : ((h⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det
          * (h : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      have hd : ((h⁻¹ * g : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Units.val_mul, Matrix.det_mul, hg1]; rw [hh1] at e; linarith
      have e2 := domain_eq_of_det_one G ρ hρ h3 L hL _ (G.mul_mem (G.inv_mem hh) hg) hd
      rw [domain_mul] at e2
      have e3 := congrArg (domain h) e2
      rwa [← domain_mul h h⁻¹, mul_inv_cancel, domain_one] at e3

/-- F3 (ii): 2L has one G-domain if L is G-invariant and exactly two otherwise. -/
theorem ncard_domains_doubled (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) (L : Sublattice) (hL : domain ρ L = L) :
    ((∀ g ∈ G, domain g L = L) → (domains G (doubled L)).ncard = 1) ∧
      (¬ (∀ g ∈ G, domain g L = L) → (domains G (doubled L)).ncard = 2) := by
  constructor
  · intro hall
    have e : domains G (doubled L) = {doubled L} := by
      ext T
      simp only [domains, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩; rw [domain_doubled, hall g hg]
      · rintro rfl; exact ⟨1, G.one_mem, by rw [domain_one]⟩
    rw [e, Set.ncard_singleton]
  · intro hnot
    obtain ⟨h, hh, hmove⟩ : ∃ h ∈ G, domain h L ≠ L := by
      by_contra hc
      exact hnot fun g hg => by by_contra hne; exact hc ⟨g, hg, hne⟩
    have e : domains G (doubled L) = {doubled L, doubled (domain h L)} := by
      ext T
      simp only [domains, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [domain_doubled]
        rcases orbit_two G ρ hρ h3 L hL hh hmove hg with e | e
        · exact Or.inl (by rw [e])
        · exact Or.inr (by rw [e])
      · rintro (rfl | rfl)
        · exact ⟨1, G.one_mem, by rw [domain_one]⟩
        · exact ⟨h, hh, by rw [domain_doubled]⟩
    rw [e, Set.ncard_pair]
    intro e'; exact hmove (doubled_injective e').symm


private theorem rho_cube_vec (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (v : Fin 2 → ℤ) :
    (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)) = v := by
  have h1 := rot3_vec ρ h3 v
  have h2 := rot3_vec ρ h3 ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)
  funext i
  have a := congrFun h1 i
  have b := congrFun h2 i
  simp only [Pi.add_apply, Pi.zero_apply] at a b
  linarith

private theorem rho_cube (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (S : Sublattice) :
    domain ρ (domain ρ (domain ρ S)) = S := by
  have hp : ρ ^ 3 = 1 := h3 ▸ pow_orderOf_eq_one ρ
  rw [← domain_mul, ← domain_mul, ← pow_three', hp, domain_one]

private theorem domain_injective (g : GL (Fin 2) ℤ) : Function.Injective (domain g) := by
  intro A B hAB
  have e := congrArg (domain g⁻¹) hAB
  rwa [← domain_mul, ← domain_mul, inv_mul_cancel, domain_one, domain_one] at e

private theorem relIndex_domain (g : GL (Fin 2) ℤ) (T L : Sublattice) :
    (domain g T).relIndex (domain g L) = T.relIndex L :=
  AddSubgroup.relIndex_map_map_of_injective T L (fun _ _ h => mulVec_inj g h)

/-- The three index-2 sublattices of a ρ-invariant L are S₀, ρS₀ and ρ²S₀. -/
private theorem index_two_mem_three (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) (L S₀ T : Sublattice)
    (hL : domain ρ L = L) (hle : S₀ ≤ L) (hidx : S₀.relIndex L = 2) (hTle : T ≤ L)
    (hT : T.relIndex L = 2) :
    T = S₀ ∨ T = domain ρ S₀ ∨ T = domain ρ (domain ρ S₀) := by
  obtain ⟨χ, hχ0, hχ⟩ := exists_char (S₀.addSubgroupOf L) hidx
  obtain ⟨ψ, hψ0, hψ⟩ := exists_char (T.addSubgroupOf L) hT
  set r := rotL ρ L hL with hr
  have hr3 : ∀ l : ↥L, r (r (r l)) = l := by
    intro l; ext1; exact rho_cube_vec ρ h3 l.1
  have hsum : χ + χ.comp r + χ.comp (r.comp r) = 0 := by
    ext l
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.zero_apply]
    rw [← map_add, ← map_add, rotL_sum ρ h3 L hL l, map_zero]
  have n1 : χ.comp r ≠ 0 := by
    intro h0; apply hχ0; ext l
    have := DFunLike.congr_fun h0 (r (r l))
    simpa [hr3] using this
  have n2 : χ.comp (r.comp r) ≠ 0 := by
    intro h0; apply hχ0; ext l
    have := DFunLike.congr_fun h0 (r l)
    simpa [hr3] using this
  have : Module.Free ℤ ↥L := inferInstanceAs (Module.Free ℤ ↥(AddSubgroup.toIntSubmodule L))
  have : Module.Finite ℤ ↥L := inferInstanceAs (Module.Finite ℤ ↥(AddSubgroup.toIntSubmodule L))
  have hcases : ψ = χ ∨ ψ = χ.comp r ∨ ψ = χ.comp (r.comp r) := by
    by_contra hcon
    simp only [not_or] at hcon
    exact hom_count (finrank_sublattice_le L) ψ χ (χ.comp r) (χ.comp (r.comp r)) hψ0
      ⟨hχ0, fun h => hcon.1 h.symm⟩ ⟨n1, fun h => hcon.2.1 h.symm⟩
      ⟨n2, fun h => hcon.2.2 h.symm⟩ hsum
  have memT : ∀ x (hx : x ∈ L), x ∈ T ↔ ψ ⟨x, hx⟩ = 0 := fun x hx =>
    AddSubgroup.mem_addSubgroupOf.symm.trans (hψ ⟨x, hx⟩).symm
  have memS : ∀ x (hx : x ∈ L), x ∈ S₀ ↔ χ ⟨x, hx⟩ = 0 := fun x hx =>
    AddSubgroup.mem_addSubgroupOf.symm.trans (hχ ⟨x, hx⟩).symm
  have hρL : ∀ x ∈ L, (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x ∈ L := fun x hx => by
    rw [← hL]; exact mem_domain.mpr ⟨x, hx, rfl⟩
  have m1 : ∀ x, x ∈ domain ρ S₀ ↔ x ∈ L ∧
      (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x) ∈ S₀ := by
    intro x
    constructor
    · rintro hx
      obtain ⟨s, hs, rfl⟩ := mem_domain.mp hx
      exact ⟨hρL s (hle hs), by rw [rho_cube_vec ρ h3]; exact hs⟩
    · rintro ⟨-, hx⟩
      exact mem_domain.mpr ⟨_, hx, rho_cube_vec ρ h3 x⟩
  have m2 : ∀ x, x ∈ domain ρ (domain ρ S₀) ↔ x ∈ L ∧ (ρ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ x ∈ S₀ := by
    intro x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_domain.mp hx
      obtain ⟨s, hs, rfl⟩ := mem_domain.mp hy
      exact ⟨hρL _ (hρL s (hle hs)), by rw [rho_cube_vec ρ h3]; exact hs⟩
    · rintro ⟨-, hx⟩
      exact mem_domain.mpr ⟨_, mem_domain.mpr ⟨_, hx, rfl⟩, rho_cube_vec ρ h3 x⟩
  rcases hcases with rfl | rfl | rfl
  · left
    ext x
    constructor
    · intro hx; exact (memS x (hTle hx)).mpr ((memT x (hTle hx)).mp hx)
    · intro hx; exact (memT x (hle hx)).mpr ((memS x (hle hx)).mp hx)
  · right; right
    ext x
    rw [m2]
    constructor
    · intro hx
      exact ⟨hTle hx, (memS _ (hρL x (hTle hx))).mpr ((memT x (hTle hx)).mp hx)⟩
    · rintro ⟨hxL, hx⟩
      exact (memT x hxL).mpr ((memS _ (hρL x hxL)).mp hx)
  · right; left
    ext x
    rw [m1]
    constructor
    · intro hx
      exact ⟨hTle hx, (memS _ (hρL _ (hρL x (hTle hx)))).mpr ((memT x (hTle hx)).mp hx)⟩
    · rintro ⟨hxL, hx⟩
      exact (memT x hxL).mpr ((memS _ (hρL _ (hρL x hxL))).mp hx)

/-- If T has index 2 in a ρ-invariant L₁ and lies in a ρ-invariant L₂, then L₁ ≤ L₂
(L₁ = T + ρT). -/
private theorem le_of_index_two (ρ : GL (Fin 2) ℤ) (h3 : orderOf ρ = 3) {L₁ L₂ T : Sublattice}
    (hL₁ : domain ρ L₁ = L₁) (hL₂ : domain ρ L₂ = L₂) (hle₁ : T ≤ L₁) (hidx : T.relIndex L₁ = 2)
    (hle₂ : T ≤ L₂) : L₁ ≤ L₂ := by
  obtain ⟨χ, -, hχ⟩ := exists_char (T.addSubgroupOf L₁) hidx
  have hne := not_invariant ρ h3 L₁ T hL₁ hidx
  have hnle : ¬ domain ρ T ≤ T := by
    intro h
    apply hne
    apply le_antisymm h
    have h2 : domain ρ (domain ρ T) ≤ domain ρ T := domain_mono ρ h
    have h3' : domain ρ (domain ρ (domain ρ T)) ≤ domain ρ (domain ρ T) := domain_mono ρ h2
    rw [rho_cube ρ h3] at h3'
    exact h3'.trans h2
  obtain ⟨t, htρ, htT⟩ : ∃ t ∈ domain ρ T, t ∉ T := by
    by_contra hc
    exact hnle fun t ht => by by_contra h'; exact hc ⟨t, ht, h'⟩
  have ht1 : t ∈ L₁ := by rw [← hL₁]; exact domain_mono ρ hle₁ htρ
  have ht2 : t ∈ L₂ := by rw [← hL₂]; exact domain_mono ρ hle₂ htρ
  intro l hl
  by_cases hlT : l ∈ T
  · exact hle₂ hlT
  · have hχl : χ ⟨l, hl⟩ ≠ 0 := fun h => hlT (AddSubgroup.mem_addSubgroupOf.mp ((hχ _).mp h))
    have hχt : χ ⟨t, ht1⟩ ≠ 0 := fun h => htT (AddSubgroup.mem_addSubgroupOf.mp ((hχ _).mp h))
    have Z : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a - b = 0 := by decide
    have hd : χ (⟨l, hl⟩ - ⟨t, ht1⟩) = 0 := by rw [map_sub]; exact Z _ _ hχl hχt
    have hdT : l - t ∈ T := AddSubgroup.mem_addSubgroupOf.mp ((hχ _).mp hd)
    have e : l = (l - t) + t := by abel
    rw [e]; exact L₂.add_mem (hle₂ hdT) ht2

/-- F3 (iii): an index-2 sublattice of L has three times as many G-domains as 2L. -/
theorem ncard_domains_index_two (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (ρ : GL (Fin 2) ℤ)
    (hρ : ρ ∈ G) (h3 : orderOf ρ = 3) (L S₀ : Sublattice) (hL : domain ρ L = L)
    (hle : S₀ ≤ L) (hidx : S₀.relIndex L = 2) :
    (domains G S₀).ncard = 3 * (domains G (doubled L)).ncard := by
  obtain ⟨hone, htwo⟩ := ncard_domains_doubled G ρ hρ h3 L hL
  have hρρL : domain (ρ * ρ) L = L := by rw [domain_mul, hL, hL]
  -- the G-domains of S₀ inside a lattice
  have hgprop : ∀ g : GL (Fin 2) ℤ, ∀ M : Sublattice, domain g L = M →
      domain g S₀ ≤ M ∧ (domain g S₀).relIndex M = 2 := by
    rintro g M rfl
    exact ⟨domain_mono g hle, by rw [relIndex_domain, hidx]⟩
  set X : Set Sublattice := {S₀, domain ρ S₀, domain ρ (domain ρ S₀)} with hX
  have hXL : ∀ T ∈ X, T ≤ L ∧ T.relIndex L = 2 := by
    rintro T (rfl | rfl | rfl)
    · exact ⟨hle, hidx⟩
    · exact hgprop ρ L hL
    · rw [← domain_mul]; exact hgprop _ L hρρL
  have hXG : ∀ T ∈ X, ∃ g ∈ G, T = domain g S₀ := by
    rintro T (rfl | rfl | rfl)
    · exact ⟨1, G.one_mem, (domain_one _).symm⟩
    · exact ⟨ρ, hρ, rfl⟩
    · exact ⟨ρ * ρ, G.mul_mem hρ hρ, by rw [domain_mul]⟩
  have hX3 : X.ncard = 3 := by
    have n1 : S₀ ≠ domain ρ S₀ := (not_invariant ρ h3 L S₀ hL hidx).symm
    have n2 : S₀ ≠ domain ρ (domain ρ S₀) := by
      intro e
      have e' := congrArg (domain ρ) e
      rw [rho_cube ρ h3] at e'
      exact not_invariant ρ h3 L S₀ hL hidx e'
    have n3 : domain ρ S₀ ≠ domain ρ (domain ρ S₀) := fun e => n1 (domain_injective ρ e)
    exact Set.ncard_eq_three.mpr ⟨_, _, _, n1, n2, n3, rfl⟩
  have inX : ∀ g ∈ G, domain g L = L → domain g S₀ ∈ X := by
    intro g _ hgL
    obtain ⟨h1, h2⟩ := hgprop g L hgL
    rcases index_two_mem_three ρ h3 L S₀ _ hL hle hidx h1 h2 with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  by_cases hall : ∀ g ∈ G, domain g L = L
  · rw [hone hall, mul_one]
    have e : domains G S₀ = X := by
      ext T
      constructor
      · rintro ⟨g, hg, rfl⟩; exact inX g hg (hall g hg)
      · intro hT; exact hXG T hT
    rw [e, hX3]
  · rw [htwo hall]
    obtain ⟨h, hh, hmove⟩ : ∃ h ∈ G, domain h L ≠ L := by
      by_contra hc
      exact hall fun g hg => by by_contra hne; exact hc ⟨g, hg, hne⟩
    -- hL is again ρ-invariant
    have hhL : domain ρ (domain h L) = domain h L := by
      obtain ⟨-, hdρ⟩ := rho_trace_det h3
      have hdetρ : (ρ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by rw [Matrix.det_fin_two]; exact hdρ
      have hd : ((h⁻¹ * ρ * h : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hdetρ, mul_one,
          ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      have e := domain_eq_of_det_one G ρ hρ h3 L hL _
        (G.mul_mem (G.mul_mem (G.inv_mem hh) hρ) hh) hd
      rw [domain_mul, domain_mul] at e
      have e2 := congrArg (domain h) e
      rwa [← domain_mul h h⁻¹, mul_inv_cancel, domain_one] at e2
    have e : domains G S₀ = X ∪ (domain h) '' X := by
      ext T
      constructor
      · rintro ⟨g, hg, rfl⟩
        rcases orbit_two G ρ hρ h3 L hL hh hmove hg with e | e
        · exact Or.inl (inX g hg e)
        · right
          have e' : domain (h⁻¹ * g) L = L := by
            rw [domain_mul, e, ← domain_mul, inv_mul_cancel, domain_one]
          refine ⟨domain (h⁻¹ * g) S₀, inX _ (G.mul_mem (G.inv_mem hh) hg) e', ?_⟩
          rw [← domain_mul, mul_inv_cancel_left]
      · rintro (hT | ⟨T', hT', rfl⟩)
        · exact hXG T hT
        · obtain ⟨g, hg, rfl⟩ := hXG T' hT'
          exact ⟨h * g, G.mul_mem hh hg, by rw [domain_mul]⟩
    have hdisj : Disjoint X ((domain h) '' X) := by
      rw [Set.disjoint_left]
      rintro T hT ⟨T', hT', rfl⟩
      obtain ⟨hTL, hTidx⟩ := hXL _ hT
      obtain ⟨hT'L, hT'idx⟩ := hXL T' hT'
      have hle' : domain h T' ≤ domain h L := domain_mono h hT'L
      have hidx' : (domain h T').relIndex (domain h L) = 2 := by rw [relIndex_domain, hT'idx]
      exact hmove (le_antisymm (le_of_index_two ρ h3 hhL hL hle' hidx' hTL)
        (le_of_index_two ρ h3 hL hhL hTL hTidx hle'))
    have hU := Set.ncard_union_eq hdisj (Set.toFinite X) ((Set.toFinite X).image _)
    rw [Set.ncard_image_of_injective X (domain_injective h), hX3] at hU
    rw [e]
    omega

private theorem domains_domain (G : Subgroup (GL (Fin 2) ℤ)) {g : GL (Fin 2) ℤ} (hg : g ∈ G)
    (X : Sublattice) : domains G (domain g X) = domains G X := by
  ext T
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨h * g, G.mul_mem hh hg, (domain_mul h g X).symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg),
      by rw [domain_mul, ← domain_mul g⁻¹, inv_mul_cancel, domain_one]⟩

/-- S1. In a mimic pair (equal overlays, not G-equivalent; G finite) one member has one G-domain
and the other three, or two and six. -/
theorem mimic_domain_counts (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex)
    (h : overlay G S = overlay G S' ∧ ¬ ∃ g ∈ G, domain g S = S') :
    ((domains G S).ncard = 1 ∧ (domains G S').ncard = 3) ∨
    ((domains G S).ncard = 2 ∧ (domains G S').ncard = 6) ∨
    ((domains G S).ncard = 3 ∧ (domains G S').ncard = 1) ∨
    ((domains G S).ncard = 6 ∧ (domains G S').ncard = 2) := by
  obtain ⟨ρ, hρ, h3, L, hL, hpair⟩ := (mimic_iff G S S' hS hS').mp h
  obtain ⟨hone, htwo⟩ := ncard_domains_doubled G ρ hρ h3 L hL
  have key : ∀ A B : Sublattice, IsMimicPair G L A B →
      ((domains G A).ncard = 1 ∧ (domains G B).ncard = 3) ∨
      ((domains G A).ncard = 2 ∧ (domains G B).ncard = 6) := by
    rintro A B ⟨⟨g, hg, rfl⟩, g', hg', S₀, hle, hidx, rfl⟩
    rw [domains_domain G hg, domains_domain G hg',
      ncard_domains_index_two G ρ hρ h3 L S₀ hL hle hidx]
    by_cases hall : ∀ g ∈ G, domain g L = L
    · have := hone hall; omega
    · have := htwo hall; omega
  rcases hpair with hp | hp <;> rcases key _ _ hp with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-- S2 (Sobrero's open cases, for every finite G). Two superlattices with at least three domains
each and the same overlay are G-equivalent. -/
theorem equivalent_of_three_le_domains (G : Subgroup (GL (Fin 2) ℤ)) [Finite G] (S S' : Sublattice)
    (hS : S.FiniteIndex) (hS' : S'.FiniteIndex) (h : overlay G S = overlay G S')
    (h3 : 3 ≤ (domains G S).ncard) (h3' : 3 ≤ (domains G S').ncard) :
    ∃ g ∈ G, domain g S = S' := by
  by_contra hne
  have := mimic_domain_counts G S S' hS hS' ⟨h, hne⟩
  omega

end SurfaceLattice
