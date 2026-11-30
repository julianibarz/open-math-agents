import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2
/- References:
Repository reduction Erdos101.erdos_101.R7 (2026), projective normalization and affine-line lemmas. https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos101.erdos_101.R7.lean
Repository reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R2 (2026), line_cap. https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R2.lean
-/

namespace OMATwoPivots
open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R7

private def area (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

private lemma mem_line_area {p q r : ℝ²} (h : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ area p q r = 0 :=
  (mem_line_iff_collinear_triple h).trans (collinear_triple_iff_det_zero p q r)

private def IsForm (f : ℝ² → ℝ) : Prop :=
  ∃ u v w : ℝ, ∀ p, f p = u * p 0 + v * p 1 + w

private lemma area_form (p q : ℝ²) : IsForm (area p q) := by
  refine ⟨p 1 - q 1, q 0 - p 0, (q 1 - p 1)*p 0 - (q 0 - p 0)*p 1, ?_⟩
  intro r
  unfold area
  ring

private lemma form_add {f g : ℝ² → ℝ} (hf : IsForm f) (hg : IsForm g) :
    IsForm (fun p => f p + g p) := by
  obtain ⟨u,v,w,h⟩ := hf
  obtain ⟨x,y,z,k⟩ := hg
  refine ⟨u+x,v+y,w+z,fun p => ?_⟩
  dsimp only
  rw [h,k]
  ring

private lemma form_mul {f : ℝ² → ℝ} (hf : IsForm f) (c : ℝ) :
    IsForm (fun p => c * f p) := by
  obtain ⟨u,v,w,h⟩ := hf
  refine ⟨c*u,c*v,c*w,fun p => ?_⟩
  dsimp only
  rw [h]
  ring

private lemma zero_line {f : ℝ² → ℝ} (hf : IsForm f) {p q r : ℝ²}
    (hpq : p ≠ q) (hp : f p = 0) (hq : f q = 0) (hr : f r ≠ 0) (z : ℝ²) :
    z ∈ line[ℝ, p, q] ↔ f z = 0 := by
  have ident : f r * area p q z - f z * area p q r =
      f p * area r q z + f q * area p r z := by
    obtain ⟨u,v,w,h⟩ := hf
    simp only [h, area]
    ring
  rw [hp, hq, zero_mul, zero_mul, add_zero] at ident
  have hr' : area p q r ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      ((mem_line_area hpq).mpr h)
    apply hr
    have H : f (AffineMap.lineMap p q t) = t * (f q - f p) + f p := by
      obtain ⟨x,y,w,hf⟩ := hf
      simp only [hf, lineMap_coord]
      ring
    rw [← ht, H, hp, hq]
    ring
  rw [mem_line_area hpq]
  constructor
  · intro h
    rw [h, mul_zero, zero_sub, neg_eq_zero] at ident
    exact (mul_eq_zero.mp ident).resolve_right hr'
  · intro h
    rw [h, zero_mul, sub_zero] at ident
    exact (mul_eq_zero.mp ident).resolve_left hr

private lemma form_along {f : ℝ² → ℝ} (hf : IsForm f) {p q : ℝ²}
    (h : p 0 ≠ q 0) :
    ∃ u v : ℝ, ∀ z ∈ line[ℝ,p,q], f z = u * z 0 + v := by
  let u := (f q - f p) / (q 0 - p 0)
  have hu : u * (q 0 - p 0) = f q - f p :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)
  refine ⟨u, f p - u * p 0, ?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have H : f (AffineMap.lineMap p q t) = t * (f q - f p) + f p := by
    obtain ⟨x,y,w,hf⟩ := hf
    simp only [hf, lineMap_coord]
    ring
  rw [H,lineMap_coord,← hu]
  ring

private lemma exists_frame {a b : ℝ²} (h : a ≠ b) : ∃ e, area a b e ≠ 0 := by
  refine ⟨WithLp.toLp 2 ![a 0 - (b 1 - a 1), a 1 + (b 0 - a 0)], ?_⟩
  change (b 0 - a 0) * (a 1 + (b 0 - a 0) - a 1) -
    (b 1 - a 1) * (a 0 - (b 1 - a 1) - a 0) ≠ 0
  intro hz
  apply h
  apply r2_ext
  · by_contra hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)), sq_nonneg (b 1 - a 1)]
  · by_contra hn
    nlinarith [sq_nonneg (b 0 - a 0), sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))]

private lemma barycentric (a b e : ℝ²) {f : ℝ² → ℝ} (hf : IsForm f) (p : ℝ²) :
    f p * area a b e = f a * area b e p + f b * area e a p + f e * area a b p := by
  obtain ⟨u,v,w,h⟩ := hf
  simp only [h,area]
  ring

private lemma frame_vals (a b e : ℝ²) :
    area b e a = area a b e ∧ area e a b = area a b e ∧
    area e a a = 0 ∧ area b e b = 0 ∧ area a b a = 0 ∧ area a b b = 0 := by
  unfold area
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · simp
  constructor
  · simp
  · ring

private noncomputable def chart (a b e p : ℝ²) : ℝ × ℝ :=
  (area b e p / area a b p, area e a p / area a b p)

private lemma chart_inj {a b e : ℝ²} (he : area a b e ≠ 0) :
    Set.InjOn (chart a b e) {p | area a b p ≠ 0} := by
  intro p hp q hq h
  change area a b p ≠ 0 at hp
  change area a b q ≠ 0 at hq
  have h0 := (div_eq_div_iff hp hq).mp (congrArg Prod.fst h)
  have h1 := (div_eq_div_iff hp hq).mp (congrArg Prod.snd h)
  have aux {f : ℝ² → ℝ} (hf : IsForm f) :
      f p * area a b q = f q * area a b p := by
    apply (mul_right_inj' he).mp
    have bp := barycentric a b e hf p
    have bq := barycentric a b e hf q
    linear_combination area a b q * bp - area a b p * bq + f a * h0 + f b * h1
  have hc := aux (f := fun _ => 1) ⟨0,0,1,by simp⟩
  simp only [one_mul] at hc
  have coord (i : Fin 2) : p i = q i := by
    have hf : IsForm (fun z => z i) := by
      fin_cases i
      · exact ⟨1,0,0,by simp⟩
      · exact ⟨0,1,0,by simp⟩
    have hi := aux hf
    change p i * area a b q = q i * area a b p at hi
    rw [hc] at hi
    exact (mul_left_inj' hp).mp hi
  exact r2_ext (coord 0) (coord 1)

private def onGraph (l p : ℝ × ℝ) : Prop := p.2 = l.1 * p.1 + l.2

private lemma first_fiber {a b e p z : ℝ²} (he : area a b e ≠ 0)
    (hp : area a b p ≠ 0) (hz : area a b z ≠ 0) :
    (chart a b e z).1 = (chart a b e p).1 ↔ z ∈ line[ℝ,b,p] := by
  obtain ⟨ha, _, _, hb, _, hzb⟩ := frame_vals a b e
  let x := (chart a b e p).1
  let f := fun r => area b e r + (-x) * area a b r
  have hf := form_add (area_form b e) (form_mul (area_form a b) (-x))
  have hb' : f b = 0 := by simp [f, hb, hzb]
  have hp' : f p = 0 := by
    dsimp [f,x,chart]
    field_simp [hp] <;> ring
  have ha' : f a ≠ 0 := by
    simpa [f, ha, (frame_vals a b e).2.2.2.2.1] using he
  have hbp : b ≠ p := by
    intro h
    exact hp (h ▸ hzb)
  rw [zero_line hf hbp hb' hp' ha']
  change area b e z / area a b z = x ↔ f z = 0
  rw [div_eq_iff hz]
  dsimp [f]
  constructor <;> intro h <;> linarith

private lemma second_fiber {a b e p z : ℝ²} (he : area a b e ≠ 0)
    (hp : area a b p ≠ 0) (hz : area a b z ≠ 0) :
    (chart a b e z).2 = (chart a b e p).2 ↔ z ∈ line[ℝ,a,p] := by
  obtain ⟨_, hb, ha, _, hza, hzb⟩ := frame_vals a b e
  let y := (chart a b e p).2
  let f := fun r => area e a r + (-y) * area a b r
  have hf := form_add (area_form e a) (form_mul (area_form a b) (-y))
  have ha' : f a = 0 := by simp [f, ha, hza]
  have hp' : f p = 0 := by
    dsimp [f,y,chart]
    field_simp [hp] <;> ring
  have hb' : f b ≠ 0 := by simpa [f, hb, hzb] using he
  have hap : a ≠ p := by
    intro h
    exact hp (h ▸ hza)
  rw [zero_line hf hap ha' hp' hb']
  change area e a z / area a b z = y ↔ f z = 0
  rw [div_eq_iff hz]
  dsimp [f]
  constructor <;> intro h <;> linarith

private lemma graph_exists {a b e p q : ℝ²} (he : area a b e ≠ 0) (hpq : p ≠ q)
    (hb : b ∉ line[ℝ,p,q]) :
    ∃ l, ∀ z, area a b z ≠ 0 → (onGraph l (chart a b e z) ↔ z ∈ line[ℝ,p,q]) := by
  let f := area p q
  have hf := area_form p q
  have hb' : f b ≠ 0 := fun h => hb ((mem_line_area hpq).mpr h)
  refine ⟨(-f a / f b, -f e / f b), fun z hz => ?_⟩
  rw [mem_line_area hpq]
  change _ ↔ f z = 0
  have eq := barycentric a b e hf z
  unfold onGraph chart
  dsimp only
  constructor
  · intro h
    field_simp [hz, hb'] at h
    have hz' : f z * area a b e = 0 := by
      linear_combination eq + h
    exact (mul_eq_zero.mp hz').resolve_right he
  · intro h
    field_simp [hz, hb']
    linear_combination -eq + area a b e * h

private lemma line_cap {W : Finset ℝ²} (h : NonCollinearFor 5 (W : Set ℝ²)) (p q : ℝ²) :
    (W.filter (fun z => z ∈ line[ℝ,p,q])).card ≤ 4 := by
  classical
  by_contra! hl
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hl)
  apply h (S : Set ℝ²) (Finset.coe_subset.mpr (hS.trans (filter_subset ..)))
    S.finite_toSet (by simpa using hc)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,q-p,fun z hz => ?_⟩
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hS hz)).2
  exact ⟨t,by simpa [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] using ht.symm⟩

private lemma form_cap {W : Finset ℝ²} (h : NonCollinearFor 5 (W : Set ℝ²))
    {f : ℝ² → ℝ} (hf : IsForm f) {r : ℝ²} (hr : f r ≠ 0) :
    (W.filter (fun p => f p = 0)).card ≤ 4 := by
  classical
  by_cases hs : (W.filter (fun p => f p = 0)).card ≤ 1
  · omega
  · have hn : (W.filter (fun p => f p = 0)).Nonempty := card_pos.mp (by omega)
    obtain ⟨p,hp⟩ := hn
    obtain ⟨q,hq,hqp⟩ := exists_mem_ne (show 1 < (W.filter (fun z => f z = 0)).card from by omega) p
    have hi := zero_line hf (Ne.symm hqp) (mem_filter.mp hp).2 (mem_filter.mp hq).2 hr
    apply le_trans (card_le_card (t := W.filter (fun z => z ∈ line[ℝ,p,q])) _) (line_cap h p q)
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(hi z).mpr (mem_filter.mp hz).2⟩

private lemma image_filter_card_le {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (P : β → Prop) [DecidablePred P] (Q : α → Prop) [DecidablePred Q]
    (h : ∀ a ∈ S, P (f a) → Q a) :
    ((S.image f).filter P).card ≤ (S.filter Q).card := by
  apply (card_le_card (t := (S.filter Q).image f) ?_).trans card_image_le
  intro b hb
  obtain ⟨hb,hP⟩ := mem_filter.mp hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h a ha hP⟩,rfl⟩

private lemma axis_cap {W : Finset ℝ²} (h : NonCollinearFor 5 (W : Set ℝ²))
    {f g : ℝ² → ℝ} (hf : IsForm f) {r o : ℝ²} (hr : f r ≠ 0)
    (ho : o ∈ W) (hfo : f o = 0) (hgo : g o = 0) :
    ((W.filter (fun p => g p ≠ 0)).filter (fun p => f p = 0)).card ≤ 3 := by
  classical
  let S := (W.filter (fun p => g p ≠ 0)).filter (fun p => f p = 0)
  have hn : o ∉ S := fun hs => (mem_filter.mp (mem_filter.mp hs).1).2 hgo
  have hs : insert o S ⊆ W.filter (fun p => f p = 0) := by
    intro p hp
    obtain rfl | hp := mem_insert.mp hp
    · exact mem_filter.mpr ⟨ho,hfo⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have H := (card_le_card hs).trans (form_cap h hf hr)
  rw [card_insert_of_notMem hn] at H
  change S.card ≤ 3
  omega
private lemma covers_line {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) {q : Fin 4 → ℝ²}
    (hq : ∀ i, q i ∈ W ∧ q i ∈ L) (hi : Function.Injective (fun i => q i 0)) :
    ∀ p ∈ W, p ∈ L → p ∈ Set.range q := by
  have qi : Function.Injective q := fun _ _ e => hi (congrArg (fun p : ℝ² => p 0) e)
  have hs : (univ.image q) ⊆ W.filter (fun p => p ∈ L) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr (hq i)
  have hc : (univ.image q).card = 4 := by
    rw [card_image_of_injective _ qi]
    simp
  have hEq := eq_of_subset_of_card_le hs (by rw [hc, four_points hL])
  intro p hp hpL
  have hp' : p ∈ W.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hp,hpL⟩
  rw [← hEq] at hp'
  obtain ⟨i,_,hi⟩ := mem_image.mp hp'
  exact ⟨i,hi⟩

private lemma covers_except {s : Fin 3 → Fin 4} (hs : Function.Injective s)
    {u j : Fin 4} (hu : ∀ i, s i ≠ u) (hj : j ≠ u) : j ∈ Set.range s := by
  have hsub : univ.image s ⊆ univ.erase u := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact mem_erase.mpr ⟨hu k, mem_univ _⟩
  have hEq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hs]; simp)
  have hj' : j ∈ univ.erase u := mem_erase.mpr ⟨hj,mem_univ _⟩
  rw [← hEq] at hj'
  obtain ⟨i,_,hi⟩ := mem_image.mp hj'
  exact ⟨i,hi⟩

private lemma ratio_coefficients {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) {q : Fin 4 → ℝ²}
    (hq : ∀ i, q i ∈ W ∧ q i ∈ L) (hi : Function.Injective (fun i => q i 0))
    {f g : ℝ² → ℝ} (hf : IsForm f) (hg : IsForm g) :
    ∃ A B C D : ℝ, ∀ p ∈ L, f p = A * p 0 + B ∧ g p = C * p 0 + D := by
  have h01 : q 0 0 ≠ q 1 0 := hi.ne (by decide)
  have hq01 : q 0 ≠ q 1 := fun h => h01 (congrArg (fun p : ℝ² => p 0) h)
  have he := line_through hL (hq 0).2 (hq 1).2 hq01
  obtain ⟨A,B,hA⟩ := form_along hf h01
  obtain ⟨C,D,hC⟩ := form_along hg h01
  exact ⟨A,B,C,D,fun p hp => ⟨hA p (he.symm ▸ hp),hC p (he.symm ▸ hp)⟩⟩

private lemma det_nonzero {A B C D : ℝ} {f g : ℝ² → ℝ} {p q : ℝ²}
    (hp : f p = A*p 0+B ∧ g p = C*p 0+D)
    (hq : f q = A*q 0+B ∧ g q = C*q 0+D)
    (h : f p * g q ≠ f q * g p) :
    A*D-B*C ≠ 0 := by
  intro hd
  apply h
  rw [hp.1,hp.2,hq.1,hq.2]
  linear_combination (p 0 - q 0) * hd

private lemma transport_trace {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {K : (Fin 4 → ℝ) → Prop} {V : (Fin 3 → ℝ) → Prop}
    (pole : ∀ x, Function.Injective x → ∀ (u : Fin 4) (A B C D : ℝ),
      A*D-B*C ≠ 0 → C*x u+D=0 →
      (∀ i, i ≠ u → C*x i+D ≠ 0) → K x →
      ∃ s : Fin 3 → Fin 4, Function.Injective s ∧ (∀ i, s i ≠ u) ∧
        V (fun i => (A*x (s i)+B)/(C*x (s i)+D)))
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) {q : Fin 4 → ℝ²}
    (hq : ∀ i, q i ∈ W ∧ q i ∈ L) (hi : Function.Injective (fun i => q i 0))
    (hk : K (fun i => q i 0))
    {f g : ℝ² → ℝ} (hf : IsForm f) (hg : IsForm g) {o p : ℝ²}
    (ho : o ∈ W) (hoL : o ∈ L) (hp : p ∈ W) (hpL : p ∈ L)
    (hfo : f o ≠ 0) (hgo : g o = 0) (hgp : g p ≠ 0)
    (other : ∀ z ∈ L, z ≠ o → g z ≠ 0) :
    ∃ z : Fin 3 → ℝ², (∀ i, z i ∈ W ∧ z i ∈ L ∧ g (z i) ≠ 0) ∧
      V (fun i => f (z i) / g (z i)) ∧ p ∈ Set.range z := by
  obtain ⟨u,hu⟩ := covers_line hL hq hi o ho hoL
  obtain ⟨j,hj⟩ := covers_line hL hq hi p hp hpL
  obtain ⟨A,B,C,D,hr⟩ := ratio_coefficients hL hq hi hf hg
  have hd := det_nonzero (hr o hoL) (hr p hpL) (by rw [hgo,mul_zero]; exact mul_ne_zero hfo hgp)
  have hz : C * q u 0 + D = 0 := by rw [← (hr _ (hq u).2).2,hu,hgo]
  have hn (i : Fin 4) (h : i ≠ u) : C * q i 0 + D ≠ 0 := by
    rw [← (hr _ (hq i).2).2]
    exact other _ (hq i).2 (fun hqio => h (hi (congrArg (fun z : ℝ² => z 0) (hqio.trans hu.symm))))
  obtain ⟨s,hs,su,hV⟩ := pole (fun i => q i 0) hi u A B C D hd hz hn hk
  refine ⟨q ∘ s, fun i => ⟨(hq _).1,(hq _).2,?_⟩, ?_, ?_⟩
  · change g (q (s i)) ≠ 0
    rw [(hr _ (hq (s i)).2).2]
    exact hn _ (su i)
  · convert hV using 1
    funext i
    dsimp
    rw [(hr _ (hq (s i)).2).1,(hr _ (hq (s i)).2).2]
  · have hju : j ≠ u := by
      intro h
      exact hgp (by rw [← hj,h,hu,hgo])
    obtain ⟨i,hi⟩ := covers_except hs su hju
    exact ⟨i,by change q (s i) = p; rw [hi,hj]⟩
private lemma sole_pole {a b o p : ℝ²} (hab : a ≠ b)
    {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (ho : o ∈ L) (hp : p ∈ L) (hzo : area a b o = 0) (hzp : area a b p ≠ 0) :
    ∀ z ∈ L, z ≠ o → area a b z ≠ 0 := by
  intro z hz hzo' hz'
  have e := line_through hL hz ho hzo'
  have e' := affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((mem_line_area hab).mpr hz') ((mem_line_area hab).mpr hzo) hzo'
  exact hzp ((mem_line_area hab).mp (e' ▸ (e.symm ▸ hp)))

end OMATwoPivots

open OMATwoPivots EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R7
open scoped Classical

-- Step H1 of reduction Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R2 (reductions/Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1 := by
  classical
  intro K V mobius pole W U F a b D cap aw bw hab uW rich hubs
  obtain ⟨e,he⟩ := exists_frame hab
  obtain ⟨faa,fbb,fba,fab,hza,hzb⟩ := frame_vals a b e
  let g := area a b
  let f := area b e
  let k := area e a
  let Q := chart a b e
  let Wf := W.filter (fun p => g p ≠ 0)
  let Uf := U.filter (fun p => g p ≠ 0)
  let H := W.filter (fun p => g p = 0)
  let Good := fun L : AffineSubspace ℝ ℝ² => ∀ p ∈ W, p ∈ L → g p ≠ 0
  let Fg := F.filter Good
  have hQ : Set.InjOn Q {p | g p ≠ 0} := chart_inj he
  have hH : H.card ≤ 4 := by
    apply le_trans (card_le_card (t := W.filter (fun p => p ∈ line[ℝ,a,b])) _) (line_cap cap a b)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_line_area hab).mpr (mem_filter.mp hp).2⟩
  have Usub : Uf ⊆ Wf := by
    intro p hp
    exact mem_filter.mpr ⟨uW (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have ufcard : U.card ≤ Uf.card + 4 := by
    have add := card_filter_add_card_filter_not (s := U) (fun p => g p ≠ 0)
    have sub : (U.filter (fun p => ¬ g p ≠ 0)) ⊆ H := by
      intro p hp
      exact mem_filter.mpr ⟨uW (mem_filter.mp hp).1,by simpa using (mem_filter.mp hp).2⟩
    exact add ▸ Nat.add_le_add_left ((card_le_card sub).trans hH) Uf.card
  have graph (L) (hL : L ∈ Fg) :
      ∃ l, ∀ z, g z ≠ 0 → (onGraph l (Q z) ↔ z ∈ L) := by
    obtain ⟨_,good⟩ := mem_filter.mp hL
    obtain ⟨hL4,q,hq,hi,_⟩ := rich L (mem_filter.mp hL).1
    have h01 : q 0 ≠ q 1 := fun h => (hi.ne (by decide : (0 : Fin 4) ≠ 1))
      (congrArg (fun p : ℝ² => p 0) h)
    have eL := line_through hL4 (hq 0).2 (hq 1).2 h01
    rw [← eL]
    exact graph_exists he h01 (fun hb => good b bw (eL ▸ hb) hzb)
  let param := fun L => if hL : L ∈ Fg then (graph L hL).choose else (0,0)
  have param_iff (L) (hL : L ∈ Fg) (z) (hz : g z ≠ 0) :
      onGraph (param L) (Q z) ↔ z ∈ L := by
    simpa only [param,dif_pos hL] using (graph L hL).choose_spec z hz
  have param_inj : Set.InjOn param (Fg : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL M hM eq
    have good := (mem_filter.mp hL).2
    obtain ⟨hL4,q,hq,hi,_⟩ := rich L (mem_filter.mp hL).1
    have hM4 := (rich M (mem_filter.mp hM).1).1
    have qM (i) : q i ∈ M := by
      have h := (param_iff L hL _ (good _ (hq i).1 (hq i).2)).mpr (hq i).2
      rw [eq] at h
      exact (param_iff M hM _ (good _ (hq i).1 (hq i).2)).mp h
    have h01 : q 0 ≠ q 1 := fun h => (hi.ne (by decide : (0 : Fin 4) ≠ 1))
      (congrArg (fun p : ℝ² => p 0) h)
    exact (line_through hL4 (hq 0).2 (hq 1).2 h01).symm.trans
      (line_through hM4 (qM 0) (qM 1) h01)
  let P := Wf.image Q
  let T := Uf.image Q
  let G := Fg.image param
  have inP {p} (hp : p ∈ W) (hz : g p ≠ 0) : Q p ∈ P :=
    mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hz⟩,rfl⟩
  have hT : T.card = Uf.card :=
    card_image_of_injOn (fun p hp q hq => hQ (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  change ∃ P G T : Finset (ℝ × ℝ), _
  refine ⟨P,G,T,card_image_le.trans (card_le_card (filter_subset ..)),hT.symm ▸ ufcard,
    image_subset_image Usub, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · let A := fun p => f p + (-x)*g p
      have hA := form_add (area_form b e) (form_mul (area_form a b) (-x))
      have ha : A a ≠ 0 := by simpa [A,f,g,faa,hza] using he
      have hb : A b = 0 := by simp [A,f,g,fab,hzb]
      apply (image_filter_card_le Wf Q _ (fun p => A p = 0) ?_).trans
        (axis_cap cap hA ha bw hb hzb)
      intro p hp hx
      have hn := (mem_filter.mp hp).2
      change f p / g p = x at hx
      have hx' := (div_eq_iff hn).mp hx
      dsimp [A]
      linarith
    · let A := fun p => k p + (-x)*g p
      have hA := form_add (area_form e a) (form_mul (area_form a b) (-x))
      have hb : A b ≠ 0 := by simpa [A,k,g,fbb,hzb] using he
      have ha : A a = 0 := by simp [A,k,g,fba,hza]
      apply (image_filter_card_le Wf Q _ (fun p => A p = 0) ?_).trans
        (axis_cap cap hA hb aw ha hza)
      intro p hp hx
      have hn := (mem_filter.mp hp).2
      change k p / g p = x at hx
      have hx' := (div_eq_iff hn).mp hx
      dsimp [A]
      linarith
  · intro l
    let A := fun p => (k p + (-l.1)*f p) + (-l.2)*g p
    have hA := form_add (form_add (area_form e a) (form_mul (area_form b e) (-l.1)))
      (form_mul (area_form a b) (-l.2))
    have hb : A b ≠ 0 := by simpa [A,k,f,g,fbb,fab,hzb] using he
    apply (image_filter_card_le Wf Q _ (fun p => A p = 0) ?_).trans
      ((card_le_card (filter_subset_filter _ (filter_subset ..))).trans (form_cap cap hA hb))
    intro p hp hx
    have hn := (mem_filter.mp hp).2
    change k p / g p = l.1 * (f p / g p) + l.2 at hx
    field_simp [hn] at hx
    dsimp [A]
    linarith
  · intro l hl
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hl
    have hg := (mem_filter.mp hL).2
    obtain ⟨hL4,q,hq,hi,hk⟩ := rich L (mem_filter.mp hL).1
    have qf (i) : g (q i) ≠ 0 := hg _ (hq i).1 (hq i).2
    have qgraph (i) := (param_iff L hL _ (qf i)).mpr (hq i).2
    have hxi : Function.Injective (fun i => (Q (q i)).1) := by
      intro i j eq
      change (Q (q i)).1 = (Q (q j)).1 at eq
      have eq' : Q (q i) = Q (q j) := by
        apply Prod.ext eq
        exact (qgraph i).trans (by rw [eq]; exact (qgraph j).symm)
      exact hi (congrArg (fun p : ℝ² => p 0) (hQ (qf i) (qf j) eq'))
    refine ⟨Q ∘ q,fun i => ⟨inP (hq i).1 (qf i), qgraph i⟩,hxi,?_⟩
    obtain ⟨A,B,C,E,hr⟩ := ratio_coefficients hL4 hq hi (area_form b e) (area_form a b)
    have det : A*E-B*C ≠ 0 := by
      apply det_nonzero (hr _ (hq 0).2) (hr _ (hq 1).2)
      intro h
      exact (by decide : (0 : Fin 4) ≠ 1) (hxi ((div_eq_div_iff (qf 0) (qf 1)).mpr h))
    have hden (i) : C*q i 0+E ≠ 0 := by
      rw [← (hr _ (hq i).2).2]
      exact qf i
    have hK := mobius (fun i => q i 0) A B C E det hden hk
    convert hK using 1
    funext i
    change area b e (q i) / area a b (q i) = _
    rw [(hr _ (hq i).2).1, (hr _ (hq i).2).2]
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨pu,pf⟩ := mem_filter.mp hp
    have pw := uW pu
    obtain ⟨⟨L,hL,haL,hpL⟩,⟨M,hM,hbM,hpM⟩,degree⟩ := hubs p pu
    refine ⟨?_, ?_⟩
    · obtain ⟨hL4,q,hq,hi,hk⟩ := rich L hL
      obtain ⟨hM4,s,hs,hsi,hsk⟩ := rich M hM
      obtain ⟨z,hz,hVx,hpx⟩ := transport_trace pole hL4 hq hi hk
        (area_form b e) (area_form a b) aw haL pw hpL (faa ▸ he) hza pf
        (sole_pole hab hL4 haL hpL hza pf)
      obtain ⟨w,hw,hVy,hpy⟩ := transport_trace pole hM4 hs hsi hsk
        (area_form e a) (area_form a b) bw hbM pw hpM (fbb ▸ he) hzb pf
        (sole_pole hab hM4 hbM hpM hzb pf)
      have nea : a ≠ p := fun eq => pf (show g p = 0 from eq ▸ hza)
      have neb : b ≠ p := fun eq => pf (show g p = 0 from eq ▸ hzb)
      have el := line_through hL4 haL hpL nea
      have em := line_through hM4 hbM hpM neb
      refine ⟨fun i => (Q (z i)).1, fun i => (Q (w i)).2, hVx, hVy, ?_, ?_, ?_⟩
      · intro i
        have eqz := (second_fiber he pf (hz i).2.2).mpr (el.symm ▸ (hz i).2.1)
        have eqw := (first_fiber he pf (hw i).2.2).mpr (em.symm ▸ (hw i).2.1)
        exact ⟨by rw [← eqz]; exact inP (hz i).1 (hz i).2.2,
          by rw [← eqw]; exact inP (hw i).1 (hw i).2.2⟩
      · obtain ⟨i,hi⟩ := hpx
        exact ⟨i,congrArg (fun z => (Q z).1) hi⟩
      · obtain ⟨i,hi⟩ := hpy
        exact ⟨i,congrArg (fun z => (Q z).2) hi⟩
    · let I := F.filter (fun L => p ∈ L)
      let B := I.filter (fun L => ¬ Good L)
      let A := I.filter Good
      have bad_count : B.card ≤ 4 := by
        apply (card_le_card (t := H.image (fun z => line[ℝ,p,z])) ?_).trans
          (card_image_le.trans hH)
        intro N hN
        obtain ⟨hpN,hn⟩ := mem_filter.mp hN
        have hn' : ¬ (∀ z ∈ W, z ∈ N → g z ≠ 0) := hn
        push Not at hn'
        obtain ⟨z,hzw,hzN,hzg⟩ := hn'
        have hpn : p ≠ z := fun eq => pf (eq.symm ▸ hzg)
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hzw,hzg⟩,
          line_through (rich N (mem_filter.mp hpN).1).1 (mem_filter.mp hpN).2 hzN hpn⟩
      have good_count : A.card ≤ (G.filter (fun l => onGraph l (Q p))).card := by
        have aFg : A ⊆ Fg := fun N hN =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hN).1).1,(mem_filter.mp hN).2⟩
        apply card_le_card_of_injOn param _ (fun N hN M hM => param_inj (aFg hN) (aFg hM))
        intro N hN
        exact mem_filter.mpr ⟨mem_image.mpr ⟨N,aFg hN,rfl⟩,
          (param_iff N (aFg hN) p pf).mpr (mem_filter.mp (mem_filter.mp hN).1).2⟩
      have hsum : A.card + B.card = I.card := card_filter_add_card_filter_not (s := I) Good
      change D ≤ (G.filter (fun l => onGraph l (Q p))).card + 4
      change D ≤ I.card at degree
      omega
