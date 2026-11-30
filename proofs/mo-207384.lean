import OMAStatements.S_mo_207384

/- References:
Pablo, A subgroup of corank 1 in a free group contains a primitive element?, 2015, https://mathoverflow.net/questions/207384
Ashot Minasyan, proposed subgroup in a comment on MathOverflow 207384, 2022, https://mathoverflow.net/questions/207384
-/

namespace OMA.P_mo_207384

-- The affine group acts on the plane over the field of seven elements.
abbrev V := ZMod 7 × ZMod 7
abbrev M := Multiplicative V
abbrev Q := MulAut M
abbrev A := SemidirectProduct M Q (MonoidHom.id Q)

def swap : Q := AddEquiv.toMultiplicative (AddEquiv.prodComm : V ≃+ V)

def scale : Q where
  toFun v := Multiplicative.ofAdd (-v.toAdd.1, 2 * v.toAdd.2)
  invFun v := Multiplicative.ofAdd (-v.toAdd.1, 4 * v.toAdd.2)
  left_inv v := by
    have h : (4 : ZMod 7) * 2 = 1 := by decide
    change (- -v.toAdd.1, 4 * (2 * v.toAdd.2)) = v.toAdd
    rw [neg_neg, ← mul_assoc, h, one_mul]
  right_inv v := by
    have h : (2 : ZMod 7) * 4 = 1 := by decide
    change (- -v.toAdd.1, 2 * (4 * v.toAdd.2)) = v.toAdd
    rw [neg_neg, ← mul_assoc, h, one_mul]
  map_mul' v w := by
    change (-(v.toAdd.1 + w.toAdd.1), 2 * (v.toAdd.2 + w.toAdd.2)) =
      (-v.toAdd.1 + -w.toAdd.1, 2 * v.toAdd.2 + 2 * w.toAdd.2)
    rw [neg_add, mul_add]

def act (g : A) (v : V) : V :=
  (g.left * g.right (Multiplicative.ofAdd v)).toAdd

lemma act_mul (g h : A) (v : V) : act (g * h) v = act g (act h v) := by
  simp only [act, SemidirectProduct.mul_left, SemidirectProduct.mul_right, MonoidHom.id_apply,
    MulAut.mul_apply]
  change ((g.left * g.right h.left) * g.right (h.right (Multiplicative.ofAdd v))).toAdd =
    (g.left * g.right (h.left * h.right (Multiplicative.ofAdd v))).toAdd
  apply congrArg Multiplicative.toAdd
  rw [g.right.map_mul, mul_assoc]

lemma act_one (v : V) : act (1 : A) v = v := by
  simp [act, SemidirectProduct.one_left, SemidirectProduct.one_right]

def fixesFirst : Subgroup A where
  carrier := {g | ∀ v : V, (act g v).1 = v.1}
  one_mem' := fun v => by rw [act_one]
  mul_mem' {g h} hg hh := fun v => by rw [act_mul, hg, hh]
  inv_mem' {g} hg := fun v => by
    have h := hg (act g⁻¹ v)
    rwa [← act_mul, mul_inv_cancel, act_one, eq_comm] at h

lemma act_swap_first (g : A) (hg : g.right = swap) (v : V) :
    (act g v).1 = g.left.toAdd.1 + v.2 := by
  unfold act
  rw [hg]
  rfl

lemma act_scale_first (g : A) (hg : g.right = scale) (v : V) :
    (act g v).1 = g.left.toAdd.1 - v.1 := by
  unfold act
  rw [hg, sub_eq_add_neg]
  rfl

lemma act_scale_second (g : A) (hg : g.right = scale) (v : V) :
    (act g v).2 = g.left.toAdd.2 + 2 * v.2 := by
  unfold act
  rw [hg]
  rfl

lemma sq_mem (g : A) (hg : g.right = scale) : g ^ 2 ∈ fixesFirst := by
  change ∀ v : V, (act (g ^ 2) v).1 = v.1
  intro v
  rw [pow_two, act_mul, act_scale_first g hg, act_scale_first g hg]
  ring

lemma cube_second (g : A) (hg : g.right = scale) (v : V) :
    (act (g ^ 3) v).2 = v.2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, act_mul, act_mul,
    act_scale_second g hg, act_scale_second g hg, act_scale_second g hg]
  have h : (7 : ZMod 7) = 0 := by decide
  linear_combination (g.left.toAdd.2 + v.2) * h

lemma conj_cube_mem (g h : A) (hg : g.right = swap) (hh : h.right = scale) :
    g * h ^ 3 * g⁻¹ ∈ fixesFirst := by
  change ∀ v : V, (act (g * h ^ 3 * g⁻¹) v).1 = v.1
  intro v
  rw [act_mul, act_mul, act_swap_first g hg, cube_second h hh,
    ← act_swap_first g hg, ← act_mul, mul_inv_cancel, act_one]

def projection : A →* Q := SemidirectProduct.rightHom

def translation : A := ⟨Multiplicative.ofAdd (1, 0), 1⟩

lemma translation_proj : projection translation = 1 := rfl

lemma translation_mul_not_mem (g : A) (hg : g ∈ fixesFirst) :
    translation * g ∉ fixesFirst := by
  intro h
  have hg0 : (act g (0, 0)).1 = 0 := hg (0, 0)
  have h0 : (act (translation * g) (0, 0)).1 = 0 := h (0, 0)
  rw [act_mul] at h0
  change 1 + (act g (0, 0)).1 = 0 at h0
  rw [hg0, add_zero] at h0
  have hne : (1 : ZMod 7) ≠ 0 := by decide
  exact hne h0

-- An assignment on a basis can be modified within one fiber of the projection.
lemma perturbBasis {F A Q ι : Type} [Group F] [Group A] [Group Q]
    (b : FreeGroupBasis ι F) (i : ι) (p : A →* Q) (f : F →* A)
    (a : A) (ha : p a = p (f (b i))) :
    ∃ f' : F →* A, p.comp f' = p.comp f ∧ f' (b i) = a := by
  classical
  let values := Function.update (f ∘ b) i a
  let f' := b.lift values
  have heval (j : ι) : f' (b j) = values j := by
    simp [f', FreeGroupBasis.lift]
  refine ⟨f', b.ext_hom _ _ fun j => ?_, ?_⟩
  · simp only [MonoidHom.comp_apply, heval, values]
    by_cases hj : j = i
    · subst j
      simpa using ha
    · rw [Function.update_of_ne hj]
      rfl
  · simp [heval, values]

abbrev F := FreeGroup ℕ

def generators : Set F :=
  Set.range (fun n : ℕ => FreeGroup.of (n + 1) ^ 2) ∪
    Set.range (fun n : ℕ => FreeGroup.of 0 * FreeGroup.of (n + 1) ^ 3 * (FreeGroup.of 0)⁻¹)

def counterexample : Subgroup F := Subgroup.closure generators

lemma generates :
    Subgroup.closure ((counterexample : Set F) ∪ {FreeGroup.of 0}) = ⊤ := by
  let K := Subgroup.closure ((counterexample : Set F) ∪ {FreeGroup.of 0})
  have hH : counterexample ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have h0 : FreeGroup.of 0 ∈ K := Subgroup.subset_closure (Or.inr rfl)
  apply top_unique
  rw [← FreeGroup.closure_range_of ℕ]
  apply (Subgroup.closure_le K).mpr
  rintro _ ⟨n, rfl⟩
  cases n with
  | zero => exact h0
  | succ n =>
    have h2 : FreeGroup.of (n + 1) ^ 2 ∈ K :=
      hH (Subgroup.subset_closure (Or.inl ⟨n, rfl⟩))
    have h3 : FreeGroup.of 0 * FreeGroup.of (n + 1) ^ 3 * (FreeGroup.of 0)⁻¹ ∈ K :=
      hH (Subgroup.subset_closure (Or.inr ⟨n, rfl⟩))
    have h3' : FreeGroup.of (n + 1) ^ 3 ∈ K := by
      convert K.mul_mem (K.mul_mem (K.inv_mem h0) h3) h0 using 1
      group
    change FreeGroup.of (n + 1) ∈ K
    convert K.mul_mem (K.inv_mem h2) h3' using 1
    group

def initial : F →* A :=
  FreeGroup.lift fun n => SemidirectProduct.inr (if n = 0 then swap else scale)

lemma right_of_generator (f : F →* A) (hf : projection.comp f = projection.comp initial)
    (n : ℕ) : (f (FreeGroup.of n)).right = if n = 0 then swap else scale := by
  have h := DFunLike.congr_fun hf (FreeGroup.of n)
  change (f (FreeGroup.of n)).right = (initial (FreeGroup.of n)).right at h
  rw [h]
  simp only [initial, FreeGroup.lift_apply_of]
  rfl

-- Every homomorphism with the prescribed linear parts preserves this coordinate on H.
lemma maps_counterexample (f : F →* A) (hf : projection.comp f = projection.comp initial)
    {w : F} (hw : w ∈ counterexample) : f w ∈ fixesFirst := by
  have h0 : (f (FreeGroup.of 0)).right = swap := by
    simpa using right_of_generator f hf 0
  have hs (n : ℕ) : (f (FreeGroup.of (n + 1))).right = scale := by
    simpa using right_of_generator f hf (n + 1)
  have hle : counterexample ≤ fixesFirst.comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · simpa only [SetLike.mem_coe, Subgroup.mem_comap, map_pow] using
        sq_mem (f (FreeGroup.of (n + 1))) (hs n)
    · simpa only [SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_inv, map_pow] using
        conj_cube_mem (f (FreeGroup.of 0)) (f (FreeGroup.of (n + 1))) h0 (hs n)
  exact hle hw

end OMA.P_mo_207384

open OMA.P_mo_207384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207384.main) := by
  intro claim
  obtain ⟨ι, b, i, hi⟩ := claim counterexample generates
  have hmem := maps_counterexample initial rfl hi
  obtain ⟨f, hf, heval⟩ := perturbBasis b i projection initial (translation * initial (b i))
    (by rw [map_mul, translation_proj, one_mul])
  have h := maps_counterexample f hf hi
  rw [heval] at h
  exact translation_mul_not_mem _ hmem h
