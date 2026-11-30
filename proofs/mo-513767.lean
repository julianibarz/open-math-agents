import OMAStatements.S_mo_513767
/- References:
B. H. Neumann, Some Remarks on Infinite Groups (1937), https://doi.org/10.1112/jlms/s1-12.46.120 — diagonal permutation group construction.
ghc1997, just (non-virtually nilpotent) quotients in residually finite groups (2026), https://mathoverflow.net/questions/513767 — problem statement.
-/
import Mathlib

-- Problem: mo-513767 (statement written in this run, statements/mo-513767.lean)
-- Credit: @julianibarz

namespace OMA.P_mo_513767

open Equiv

universe u

abbrev Point (n : ℕ) := ZMod (n + 3)
abbrev Ambient := (n : ULift.{u} ℕ) → Perm (Point n.down)

def rotationAt (n : ℕ) : Perm (Point n) := Equiv.addRight 1

def rotation : Ambient.{u} := fun n => rotationAt n.down

def adjacent (n i : ℕ) : Perm (Point n) :=
  Equiv.swap (i : Point n) ((i + 1 : ℕ) : Point n)

def transposition : Ambient.{u} := fun n => adjacent n.down 0

def diagonal : Subgroup Ambient.{u} := Subgroup.closure {rotation, transposition}

abbrev Counterexample := diagonal.{u}

def t : Counterexample.{u} := ⟨rotation, Subgroup.subset_closure (by simp)⟩

def a : Counterexample.{u} := ⟨transposition, Subgroup.subset_closure (by simp)⟩

def shifted (i : ℕ) : Counterexample.{u} := t ^ i * a * (t ^ i)⁻¹

def coord (n : ℕ) : Counterexample.{u} →* Perm (Point n) :=
  (Pi.evalMonoidHom (fun i : ULift.{u} ℕ => Perm (Point i.down)) ⟨n⟩).comp diagonal.subtype

lemma coords_injective {x y : Counterexample.{u}} (h : ∀ n, coord n x = coord n y) :
    x = y := Subtype.ext (funext (fun n => h n.down))

lemma closure_generators : Subgroup.closure ({t, a} : Set Counterexample.{u}) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hle : diagonal ≤ (Subgroup.closure ({t, a} : Set Counterexample.{u})).map diagonal.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    rcases (show y = rotation ∨ y = transposition from by simpa using hy) with rfl | rfl
    · exact ⟨t, Subgroup.subset_closure (by simp), rfl⟩
    · exact ⟨a, Subgroup.subset_closure (by simp), rfl⟩
  obtain ⟨z, hz, hz'⟩ := hle x.property
  exact (Subtype.ext hz' : z = x) ▸ hz

lemma finite_generation : Group.FG Counterexample.{u} :=
  Group.fg_iff.mpr ⟨{t, a}, closure_generators, (Set.finite_singleton a).insert t⟩

lemma residually_finite : Group.ResiduallyFinite Counterexample.{u} := by
  constructor
  apply eq_bot_iff.mpr
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  rw [Subgroup.mem_bot]
  apply coords_injective
  intro n
  let N : FiniteIndexNormalSubgroup Counterexample.{u} := ⟨(coord n).ker, inferInstance, inferInstance⟩
  exact hx N

lemma pow_rotation_apply (n i : ℕ) (x : Point n) :
    (rotationAt n ^ i) x = x + i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Perm.mul_apply, ih, Nat.cast_succ]
    change (x + 1) + (i : Point n) = x + (i + 1)
    abel

lemma swap_naturality {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x y z : α) :
    Equiv.swap (f x) (f y) (f z) = f (Equiv.swap x y z) := by
  simp only [Equiv.swap_apply_def, hf.eq_iff]
  split <;> (try split) <;> rfl

lemma coord_shifted (n i : ℕ) : coord.{u} n (shifted i) = adjacent n i := by
  simp only [shifted, map_mul, map_pow, map_inv]
  apply mul_inv_eq_iff_eq_mul.mpr
  change (rotationAt n ^ i) * adjacent n 0 = adjacent n i * (rotationAt n ^ i)
  ext x
  simp only [Perm.mul_apply]
  have h := swap_naturality (rotationAt n ^ i).injective (0 : Point n) 1 x
  simp only [pow_rotation_apply, zero_add] at h
  simpa only [adjacent, pow_rotation_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_succ,
    zero_add, add_comm (1 : Point n)] using h.symm

lemma cast_ne (n x y : ℕ) (hx : x < n + 3) (hy : y < n + 3) (h : x ≠ y) :
    (x : Point n) ≠ (y : Point n) := by
  intro he
  exact h (by simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
    using congrArg ZMod.val he)

lemma swap_commute {α : Type} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (Equiv.swap a b) (Equiv.swap c d) := by
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases xa : x = a
  · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (xa ▸ hac) (xa ▸ had))
  by_cases xb : x = b
  · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (xb ▸ hbc) (xb ▸ hbd))
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne xa xb)

lemma adjacent_commute (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    Commute (adjacent n 0) (adjacent n k) := by
  apply swap_commute <;> apply cast_ne <;> omega

lemma swap_pair_cube {α : Type} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) ^ 3 = 1 := by
  ext x
  by_cases xa : x = a
  · subst x
    simp [pow_succ, Perm.mul_apply, Equiv.swap_apply_def, hab, hac, Ne.symm hac, Ne.symm hbc]
  by_cases xb : x = b
  · subst x
    simp [pow_succ, Perm.mul_apply, Equiv.swap_apply_def, hab, hac, Ne.symm hac, Ne.symm hbc]
  by_cases xc : x = c
  · subst x
    simp [pow_succ, Perm.mul_apply, Equiv.swap_apply_def, hab, hac, Ne.symm hac, Ne.symm hbc]
  simp [pow_succ, Perm.mul_apply, Equiv.swap_apply_def, xa, xb, xc]

lemma adjacent_relation : (a.{u} * shifted 1) ^ 3 = 1 := by
  apply coords_injective
  intro n
  rw [map_pow, map_mul, map_one, coord_shifted, show coord n a = adjacent n 0 from rfl]
  exact swap_pair_cube (cast_ne n 0 1 (by omega) (by omega) (by omega))
    (cast_ne n 0 2 (by omega) (by omega) (by omega))
    (cast_ne n 1 2 (by omega) (by omega) (by omega))

lemma a_involution : a.{u} * a = 1 := by
  apply coords_injective
  intro n
  rw [map_mul, map_one]
  exact Equiv.swap_mul_self _ _

end OMA.P_mo_513767

namespace OMA.P_mo_513767

open OMA.S_mo_513767

universe u v
variable {G : Type u} [Group G] {Q : Type v} [Group Q]

lemma finite_index_avoiding [Group.ResiduallyFinite G] (K : Subgroup G) [Finite K] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ K, x ∈ H → x = 1 := by
  classical
  have hex (x : K) : ∃ N : FiniteIndexNormalSubgroup G, x.val ∈ N.toSubgroup → x.val = 1 := by
    by_cases he : x.val = 1
    · exact ⟨⟨⊤, inferInstance, inferInstance⟩, fun _ => he⟩
    · by_contra! hn
      have hh : x.val ∈ ⨅ N, (N : FiniteIndexNormalSubgroup G).toSubgroup :=
        Subgroup.mem_iInf.mpr (fun N => (hn N).1)
      rw [Group.ResiduallyFinite.iInf_eq_bot, Subgroup.mem_bot] at hh
      exact he hh
  choose N hN using hex
  refine ⟨⨅ x, (N x).toSubgroup, Subgroup.finiteIndex_iInf (fun _ => inferInstance), ?_⟩
  exact fun x hx hm => hN ⟨x, hx⟩ (Subgroup.mem_iInf.mp hm ⟨x, hx⟩)

lemma nilpotent_of_embedding (f : G →* Q) (hf : Function.Injective f)
    (hQ : Group.IsNilpotent Q) : Group.IsNilpotent G := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hQ
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n, eq_bot_iff.mpr ?_⟩
  have hm : Subgroup.map f ((⊤ : Subgroup G).lowerCentralSeries n) ≤ ⊥ := by
    rw [Subgroup.map_lowerCentralSeries, ← hn]
    exact Subgroup.lowerCentralSeries_mono n le_top
  intro x hx
  have hxq := hm (Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)
  rw [Subgroup.mem_bot] at hxq ⊢
  exact hf (hxq.trans (map_one f).symm)

lemma virtuallyNilpotent_of_finite_kernel [Group.ResiduallyFinite G]
    (K : Subgroup G) [K.Normal] [Finite K] (h : VirtuallyNilpotent (G ⧸ K)) :
    VirtuallyNilpotent G := by
  obtain ⟨D, hD, havoid⟩ := finite_index_avoiding K
  obtain ⟨L, hL, hnil⟩ := h
  let p := QuotientGroup.mk' K
  let g := (QuotientGroup.mk' L.normalCore).comp p
  let J := D ⊓ g.ker
  let f : J →* L := (p.comp J.subtype).codRestrict L (fun x => by
    have h : g x.val = 1 := x.property.2
    exact L.normalCore_le ((QuotientGroup.eq_one_iff (p x.val)).mp h))
  refine ⟨J, inferInstance, nilpotent_of_embedding f ?_ hnil⟩
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  have hp : p x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  exact havoid _ ((QuotientGroup.eq_one_iff x.val).mp hp) x.property.1

lemma finite_normal_eq_bot [Group.ResiduallyFinite G]
    (h : JustNonVirtuallyNilpotent G) (K : Subgroup G) [K.Normal] [Finite K] :
    K = ⊥ := by
  by_contra hk
  exact h.1 (virtuallyNilpotent_of_finite_kernel K (h.2 K inferInstance hk))

lemma virtuallyNilpotent_of_commutative [IsMulCommutative G] : VirtuallyNilpotent G :=
  ⟨⊤, inferInstance, (Group.isNilpotent_iff _).mpr
    ⟨1, (Subgroup.upperCentralSeries_one _).trans Subgroup.center_eq_top⟩⟩

end OMA.P_mo_513767
namespace OMA.P_mo_513767

open OMA.S_mo_513767
open scoped commutatorElement

universe u v

lemma shifted_zero : shifted.{u} 0 = a := by simp [shifted]

lemma shifted_involution (i : ℕ) : shifted.{u} i * shifted i = 1 := by
  unfold shifted
  calc
    _ = t ^ i * (a * a) * (t ^ i)⁻¹ := by group
    _ = 1 := by rw [a_involution, mul_one, mul_inv_cancel]

lemma map_shifted_period {Q : Type v} [Group Q] (f : Counterexample.{u} →* Q)
    (m i : ℕ) (hm : f t ^ m = 1) : f (shifted (m + i)) = f (shifted i) := by
  simp only [shifted, map_mul, map_pow, map_inv, pow_add, hm, one_mul]

def tailHom (k : ℕ) :
    Counterexample.{u} →* ((n : {n : ℕ // k ≤ n}) → Equiv.Perm (Point n.val)) :=
  MonoidHom.pi (fun n => coord n.val)

def tail (k : ℕ) : Subgroup Counterexample.{u} := (tailHom k).ker

instance tailNormal (k : ℕ) : (tail.{u} k).Normal :=
  inferInstanceAs ((tailHom k).ker.Normal)

lemma mem_tail (k : ℕ) (x : Counterexample.{u}) :
    x ∈ tail k ↔ ∀ n, k ≤ n → coord n x = 1 := by
  change tailHom k x = 1 ↔ _
  constructor
  · intro h n hn
    exact congrFun h ⟨n, hn⟩
  · intro h
    funext n
    exact h n.val n.property

lemma finite_tail (k : ℕ) : Finite (tail.{u} k) := by
  apply Finite.of_injective (fun (x : tail k) (n : Fin k) => coord n.val x.val)
  intro x y h
  apply Subtype.ext
  apply coords_injective
  intro n
  by_cases hn : n < k
  · exact congrFun h ⟨n, hn⟩
  · have hkn := Nat.le_of_not_gt hn
    exact ((mem_tail k x.val).mp x.property n hkn).trans
      (((mem_tail k y.val).mp y.property n hkn).symm)

lemma finite_image_commute {F : Type v} [Group F] [Finite F] (f : Counterexample.{u} →* F)
    (hkill : ∀ k, tail k ≤ f.ker) : Commute (f t) (f a) := by
  let m := orderOf (f t) * 3
  have hm : f t ^ m = 1 := by
    change f t ^ (orderOf (f t) * 3) = 1
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hm2 : 2 ≤ m := by have := orderOf_pos (f t); omega
  have htail : ⁅a, shifted (m + 1)⁆ ∈ tail (m + 1) := by
    apply (mem_tail _ _).mpr
    intro n hn
    rw [map_commutatorElement, coord_shifted, show coord n a = adjacent n 0 from rfl]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (adjacent_commute n (m + 1) (by omega) hn)
  have hc : Commute (f a) (f (shifted 1)) := by
    have h := MonoidHom.mem_ker.mp (hkill _ htail)
    rw [map_commutatorElement, map_shifted_period f m 1 hm] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp h
  have ha : f a * f a = 1 := by rw [← map_mul, a_involution, map_one]
  have hb : f (shifted 1) * f (shifted 1) = 1 := by
    rw [← map_mul, shifted_involution, map_one]
  have h2 : (f a * f (shifted 1)) ^ 2 = 1 := by
    rw [hc.mul_pow, pow_two, pow_two, ha, hb, one_mul]
  have h3 : (f a * f (shifted 1)) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, adjacent_relation, map_one]
  have hprod : f a * f (shifted 1) = 1 := by
    rwa [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h2, one_mul] at h3
  have he : f a = f (shifted 1) := calc
    f a = f a * 1 := (mul_one _).symm
    _ = f a * (f a * f (shifted 1)) := by rw [hprod]
    _ = f (shifted 1) := by rw [← mul_assoc, ha, one_mul]
  apply mul_inv_eq_iff_eq_mul.mp
  simpa [shifted] using he.symm

lemma commutative_of_tail_killed {Q : Type v} [Group Q] [Group.ResiduallyFinite Q]
    (f : Counterexample.{u} →* Q) (hf : Function.Surjective f)
    (hkill : ∀ k, tail k ≤ f.ker) : IsMulCommutative Q := by
  have hc : Commute (f t) (f a) := by
    have h : ⁅f t, f a⁆ ∈ ⨅ N, (N : FiniteIndexNormalSubgroup Q).toSubgroup := by
      apply Subgroup.mem_iInf.mpr
      intro N
      let p := QuotientGroup.mk' N.toSubgroup
      let g := p.comp f
      have hg := finite_image_commute g (fun k x hx => by
        change p (f x) = 1
        rw [MonoidHom.mem_ker.mp (hkill k hx), map_one])
      apply (QuotientGroup.eq_one_iff _).mp
      change p ⁅f t, f a⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr hg
    rw [Group.ResiduallyFinite.iInf_eq_bot, Subgroup.mem_bot] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp h
  let C := Subgroup.closure ({f t, f a} : Set Q)
  have htop : C = ⊤ := by
    have hle : Subgroup.closure ({t, a} : Set Counterexample.{u}) ≤ C.comap f := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases (show x = t ∨ x = a from by simpa using hx) with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    rw [closure_generators] at hle
    apply eq_top_iff.mpr
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    exact hle (Subgroup.mem_top x)
  have hC : IsMulCommutative C := Subgroup.isMulCommutative_closure (by
    intro x hx y hy
    rcases (show x = f t ∨ x = f a from by simpa using hx) with rfl | rfl <;>
      rcases (show y = f t ∨ y = f a from by simpa using hy) with rfl | rfl
    · rfl
    · exact hc
    · exact hc.symm
    · rfl)
  rw [htop] at hC
  exact ⟨⟨fun x y => congrArg Subtype.val
    (hC.is_comm.comm ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩)⟩⟩

lemma no_residually_finite_just_quotient {Q : Type v} [Group Q] [Group.ResiduallyFinite Q]
    (f : Counterexample.{u} →* Q) (hf : Function.Surjective f)
    (hQ : JustNonVirtuallyNilpotent Q) : False := by
  have hk (k : ℕ) : tail k ≤ f.ker := by
    let : (Subgroup.map f (tail k)).Normal := (tailNormal k).map f hf
    let : Finite (tail k) := finite_tail k
    let : Finite (Subgroup.map f (tail k)) := Finite.of_surjective
      (fun x : tail k => (⟨f x.val, Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩ :
        Subgroup.map f (tail k))) (by
          intro y
          obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp y.property
          exact ⟨⟨x, hx⟩, Subtype.ext he⟩)
    have he := finite_normal_eq_bot hQ (Subgroup.map f (tail k))
    intro x hx
    have hmem : f x ∈ Subgroup.map f (tail k) := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    rwa [he] at hmem
  let : IsMulCommutative Q := commutative_of_tail_killed f hf hk
  exact hQ.1 virtuallyNilpotent_of_commutative

end OMA.P_mo_513767
namespace OMA.P_mo_513767

open Equiv OMA.S_mo_513767
open scoped commutatorElement

universe u

def iteratedComm {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => y
  | n + 1 => ⁅iteratedComm x y n, x⁆

lemma iteratedComm_mem {G : Type*} [Group G] (x y : G) (n : ℕ) :
    iteratedComm x y n ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => exact Subgroup.mem_top y
  | succ n ih =>
    rw [iteratedComm, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top x)

lemma map_iteratedComm {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (x y : G) (n : ℕ) : f (iteratedComm x y n) = iteratedComm (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedComm, map_commutatorElement, ih, iteratedComm]

def smallA : Perm (Fin 3) := Equiv.swap 0 1

def smallB : Perm (Fin 3) := Equiv.swap 1 2

lemma small_iteratedComm_ne (n : ℕ) : iteratedComm smallA smallB n ≠ 1 := by
  have step0 : ⁅smallB, smallA⁆ = smallA * smallB := by
    ext x
    fin_cases x <;> decide
  have step1 : ⁅smallA * smallB, smallA⁆ = smallB * smallA := by
    ext x
    fin_cases x <;> decide
  have step2 : ⁅smallB * smallA, smallA⁆ = smallA * smallB := by
    ext x
    fin_cases x <;> decide
  have aux (i : ℕ) : iteratedComm smallA smallB (i + 1) = smallA * smallB ∨
      iteratedComm smallA smallB (i + 1) = smallB * smallA := by
    induction i with
    | zero => exact Or.inl step0
    | succ i ih =>
      change ⁅iteratedComm smallA smallB (i + 1), smallA⁆ = smallA * smallB ∨
        ⁅iteratedComm smallA smallB (i + 1), smallA⁆ = smallB * smallA
      rcases ih with h | h
      · exact Or.inr (by rw [h, step1])
      · exact Or.inl (by rw [h, step2])
  cases n with
  | zero =>
    intro h
    exact (by decide : smallB (1 : Fin 3) ≠ 1)
      (congrArg (fun p : Perm (Fin 3) => p 1) h)
  | succ n =>
    rcases aux n with h | h
    · rw [h]
      intro he
      exact (by decide : (smallA * smallB) (0 : Fin 3) ≠ 0)
        (congrArg (fun p : Perm (Fin 3) => p 0) he)
    · rw [h]
      intro he
      exact (by decide : (smallB * smallA) (0 : Fin 3) ≠ 0)
        (congrArg (fun p : Perm (Fin 3) => p 0) he)

lemma semiconj_mul {α β : Type} {f : α → β}
    {p r : Perm α} {q s : Perm β}
    (hp : Function.Semiconj f p q) (hr : Function.Semiconj f r s) :
    Function.Semiconj f (p * r : Perm α) (q * s : Perm β) := by
  intro x
  change f (p (r x)) = q (s (f x))
  rw [hp (r x), hr x]

lemma semiconj_inv {α β : Type} {f : α → β} {p : Perm α} {q : Perm β}
    (hp : Function.Semiconj f p q) :
    Function.Semiconj f (p⁻¹ : Perm α) (q⁻¹ : Perm β) := by
  intro x
  change f (p.symm x) = q.symm (f x)
  apply q.injective
  rw [q.apply_symm_apply, ← hp (p.symm x), p.apply_symm_apply]

lemma semiconj_iteratedComm {α β : Type} {f : α → β}
    {p r : Perm α} {q s : Perm β}
    (hp : Function.Semiconj f p q) (hr : Function.Semiconj f r s) (n : ℕ) :
    Function.Semiconj f (iteratedComm (G := Perm α) p r n)
      (iteratedComm (G := Perm β) q s n) := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    simp only [iteratedComm, commutatorElement_def]
    exact semiconj_mul (semiconj_mul (semiconj_mul ih hp) (semiconj_inv ih))
      (semiconj_inv hp)

def firstThree (n : ℕ) (i : Fin 3) : Point n := i.val

lemma firstThree_injective (n : ℕ) : Function.Injective (firstThree n) := by
  intro i j h
  apply Fin.ext
  have hi : i.val < n + 3 := by omega
  have hj : j.val < n + 3 := by omega
  exact of_not_not (fun hne => cast_ne n i.val j.val hi hj hne h)

lemma firstThree_fixed (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk : n ≤ k) (hk' : k ≤ n + 1)
    (x : Fin 3) : adjacent n k (firstThree n x) = firstThree n x := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact cast_ne n x.val k (by omega) (by omega) (by omega)
  · exact cast_ne n x.val (k + 1) (by omega) (by omega) (by omega)

lemma not_virtually_nilpotent : ¬ VirtuallyNilpotent Counterexample.{u} := by
  rintro ⟨H, hH, hnil⟩
  let f := QuotientGroup.mk' H.normalCore
  let m := orderOf (f t) * 3
  have hm : f t ^ m = 1 := by
    change f t ^ (orderOf (f t) * 3) = 1
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have hm3 : 3 ≤ m := by have := orderOf_pos (f t); omega
  let b : H := ⟨a * shifted m, H.normalCore_le ((QuotientGroup.eq_one_iff _).mp (by
    change f (a * shifted m) = 1
    have hper := map_shifted_period f m 0 hm
    rw [Nat.add_zero, shifted_zero] at hper
    rw [map_mul, hper, ← map_mul, a_involution, map_one]))⟩
  let c : H := ⟨shifted 1 * shifted (m + 1), H.normalCore_le ((QuotientGroup.eq_one_iff _).mp (by
    change f (shifted 1 * shifted (m + 1)) = 1
    rw [map_mul, map_shifted_period f m 1 hm, ← map_mul, shifted_involution, map_one]))⟩
  let r := (coord m).comp H.subtype
  have hb : r b = adjacent m 0 * adjacent m m := by
    change coord m (a * shifted m) = _
    rw [map_mul, coord_shifted]
    rfl
  have hc : r c = adjacent m 1 * adjacent m (m + 1) := by
    change coord m (shifted 1 * shifted (m + 1)) = _
    simp only [map_mul, coord_shifted]
  have hbs : Function.Semiconj (firstThree m) smallA (r b) := by
    intro x
    rw [hb, Perm.mul_apply, firstThree_fixed m hm3 m (by omega) (by omega)]
    exact (swap_naturality (firstThree_injective m) 0 1 x).symm
  have hcs : Function.Semiconj (firstThree m) smallB (r c) := by
    intro x
    rw [hc, Perm.mul_apply, firstThree_fixed m hm3 (m + 1) (by omega) (by omega)]
    exact (swap_naturality (firstThree_injective m) 1 2 x).symm
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnil
  have hmem := iteratedComm_mem b c n
  rw [hn, Subgroup.mem_bot] at hmem
  have hs := semiconj_iteratedComm hbs hcs n
  rw [← map_iteratedComm, hmem, map_one] at hs
  apply small_iteratedComm_ne n
  apply Equiv.ext
  intro x
  exact firstThree_injective m (hs x)

end OMA.P_mo_513767

open OMA.P_mo_513767

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513767.main) := by
  intro h
  obtain ⟨N, hN, hres, hjust⟩ :=
    h (↥Counterexample) finite_generation residually_finite not_virtually_nilpotent
  exact no_residually_finite_just_quotient (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hjust

