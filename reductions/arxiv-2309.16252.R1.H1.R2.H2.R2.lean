import OMAReductions.R_arxiv_2309_16252_R1_H1_R2

/-!
# Generating tables in finite Frattini extensions

Credit: @NoahWLono, arxiv-2309.16252.R1.H1.R2.H2.

The first hypothesis is the finite conjugate generation input. It is motivated
by Nikolov and Segal, arXiv:1102.3037, Theorem 1.1. Over the maximal semisimple
quotient of a perfect group take a minimal supplement, which is itself perfect,
and lift a generating set. Compare the reductions by @Ethant35 at R2.H1.R3
and R3.H2.R1.H3.R1. We leave the finite group input explicit.

The second hypothesis is a bounded partial multiplication table problem.
Each group may use a different table. The only test on a table is linear
over prime fields. Repeating the generating tuple on conjugate copies
preserves this property. Infinitely many stages share a single table.
Its presented group has no quotient of prime order and is therefore perfect.
Lifting through the commutator subgroup of the free group produces fixed
words for all these stages. Neither hypothesis assumes any common words.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R2

open Function Subgroup Filter

/-- The finite conjugate generation input for perfect groups. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ closure (s : Set G) = ⊤) →
    ∃ U : Subgroup G, commutator U = ⊤ ∧
      (∃ s : Finset U, s.card ≤ d ∧ closure (s : Set U) = ⊤) ∧
      (∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
        (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
        (∀ i, commutator (S i) = ⊤) ∧
        ∃ f : U →* ∀ i, S i, Surjective f ∧ f.ker ≤ frattini U) ∧
      ∃ c : Fin m → G, (⨆ i, U.map (MulAut.conj (c i)).toMonoidHom) = ⊤

/-- A purely finite table condition on Frattini covers of semisimple groups. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ n : ℕ, ∀ (U : Type) [Group U] [Finite U],
    commutator U = ⊤ →
    (∃ s : Finset U, s.card ≤ d ∧ closure (s : Set U) = ⊤) →
    (∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
      (∀ i, commutator (S i) = ⊤) ∧
      ∃ f : U →* ∀ i, S i, Surjective f ∧ f.ker ≤ frattini U) →
    ∃ x : Fin n → U, closure (Set.range x) = ⊤ ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p),
        (∀ i j k, x i * x j = x k → a i + a j = a k) → ∀ i, a i = 0



/-- Every nontrivial finitely generated abelian group detects a prime label. -/
theorem prime_label (A : Type) [CommGroup A] [Group.FG A] [Nontrivial A] :
    ∃ (p : ℕ) (_ : p.Prime) (g : A →* Multiplicative (ZMod p)) (a : A), g a ≠ 1 := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let L : Subgroup A ≃o Submodule ℤ (Additive A) :=
    Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule
  have : IsCoatomic (Subgroup A) := L.isCoatomic_iff.mpr inferInstance
  obtain ⟨M,hm,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup A)).resolve_left bot_ne_top
  have : Nontrivial (A ⧸ M) := QuotientGroup.nontrivial_iff.mpr hm.1
  let J : Subgroup (A ⧸ M) ≃o Set.Ici M := QuotientGroup.comapMk'OrderIso M
  have : IsSimpleOrder (Subgroup (A ⧸ M)) :=
    J.isSimpleOrder_iff.mpr
      (Set.isSimpleOrder_Ici_iff_isCoatom.mpr hm)
  have : IsSimpleGroup (A ⧸ M) := ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  let p := Nat.card (A ⧸ M)
  have hp : Fact p.Prime := ⟨IsSimpleGroup.prime_card⟩
  let e : (A ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq rfl (Nat.card_zmod p)
  obtain ⟨x,hx⟩ := exists_ne (1 : A ⧸ M)
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective M x
  refine ⟨p,hp.out,e.toMonoidHom.comp (QuotientGroup.mk' M),y,fun h => hx ?_⟩
  exact e.injective (h.trans e.map_one.symm)

open scoped IsMulCommutative in
theorem perfect_of_no_labels (G : Type) [Group G] [Group.FG G]
    (h : ∀ (p : ℕ) [Fact p.Prime] (f : G →* Multiplicative (ZMod p)), ∀ x, f x = 1) :
    commutator G = ⊤ := by
  by_contra bad
  have : Nontrivial (G ⧸ commutator G) := QuotientGroup.nontrivial_iff.mpr bad
  have : IsMulCommutative (G ⧸ commutator G) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  obtain ⟨p,hp,g,a,ha⟩ := prime_label (G ⧸ commutator G)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (commutator G) a
  exact ha (h p (g.comp (QuotientGroup.mk' (commutator G))) x)




/-- The same commutator words work for every generating realization of a rigid table. -/
theorem table_words {n : ℕ} (T : Set (Fin n × Fin n × Fin n))
    (rig : ∀ (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p),
      (∀ i j k, (i,j,k) ∈ T → a i + a j = a k) → ∀ i, a i = 0) :
    ∃ w : Fin n → commutator (FreeGroup (Fin n)),
      ∀ (H : Type) [Group H] (x : Fin n → H),
      (∀ i j k, (i,j,k) ∈ T → x i * x j = x k) →
      Subgroup.closure (Set.range x) = ⊤ →
      ∃ f : FreeGroup (Fin n) →* H, Surjective f ∧
        ∀ i, f (FreeGroup.of i) = f (w i).val := by
  let R : Set (FreeGroup (Fin n)) :=
    {u | ∃ i j k, (i,j,k) ∈ T ∧
      u = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of k)⁻¹}
  let q := PresentedGroup.mk R
  have sur : Surjective q := PresentedGroup.mk_surjective R
  have : Group.FG (PresentedGroup R) := Group.fg_of_surjective sur
  have perfect : commutator (PresentedGroup R) = ⊤ := by
    apply perfect_of_no_labels
    intro p _ g z
    suffices z ∈ g.ker from this
    apply PresentedGroup.generated_by R g.ker _ z
    intro i
    let a (j : Fin n) := (g (PresentedGroup.of j)).toAdd
    have ha : ∀ j k l, (j,k,l) ∈ T → a j + a k = a l := by
      intro j k l h
      have eq : PresentedGroup.of (rels := R) j * PresentedGroup.of k =
          PresentedGroup.of l := by
        unfold PresentedGroup.of
        rw [← map_mul]
        exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨j,k,l,h,rfl⟩
      have ef := congrArg g eq
      rw [map_mul] at ef
      exact congrArg Multiplicative.toAdd ef
    exact congrArg Multiplicative.ofAdd (rig p a ha i)
  have full : (commutator (FreeGroup (Fin n))).map q = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ sur,
      ← commutator_def, perfect]
  have lift (i : Fin n) :
      ∃ u : commutator (FreeGroup (Fin n)), q (FreeGroup.of i) = q u.val := by
    have mem : q (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin n))).map q := by
      rw [full]
      exact Subgroup.mem_top _
    obtain ⟨u,hu,e⟩ := Subgroup.mem_map.mp mem
    exact ⟨⟨u,hu⟩,e.symm⟩
  choose w hw using lift
  refine ⟨w,?_⟩
  intro H _ x ok gen
  have rel : ∀ u ∈ R, FreeGroup.lift x u = 1 := by
    rintro _ ⟨i,j,k,h,rfl⟩
    simp [ok i j k h]
  let g := PresentedGroup.toGroup rel
  refine ⟨g.comp q,MonoidHom.range_eq_top.mp (top_unique ?_),fun i => congrArg g (hw i)⟩
  rw [← gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨FreeGroup.of i,PresentedGroup.toGroup.of rel⟩




theorem conj_tuple {G : Type} [Group G] {m n : ℕ}
    (U : Subgroup G) (x : Fin n → U) (gen : Subgroup.closure (Set.range x) = ⊤)
    (rig : ∀ (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p),
      (∀ i j k, x i * x j = x k → a i + a j = a k) → ∀ i, a i = 0)
    (c : Fin m → G) (hc : (⨆ i, U.map (MulAut.conj (c i)).toMonoidHom) = ⊤) :
    ∃ y : Fin (m*n) → G, Subgroup.closure (Set.range y) = ⊤ ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Fin (m*n) → ZMod p),
        (∀ i j k, y i * y j = y k → a i + a j = a k) → ∀ i, a i = 0 := by
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  let f (i : Fin m) := (MulAut.conj (c i)).toMonoidHom.comp U.subtype
  let y (k : Fin (m*n)) := f (e.symm k).1 (x (e.symm k).2)
  have ye (i : Fin m) (j : Fin n) : y (e (i,j)) = f i (x j) := by simp [y]
  refine ⟨y, ?_, ?_⟩
  · apply top_unique
    rw [← hc]
    apply iSup_le
    intro i
    have h : (⊤ : Subgroup U) ≤ (Subgroup.closure (Set.range y)).comap (f i) := by
      rw [← gen]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      exact Subgroup.subset_closure (Set.mem_range.mpr ⟨e (i,j), ye i j⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact h (Subgroup.mem_top (⟨u,hu⟩ : U))
  · intro p _ a ha k
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
    refine rig p (fun t => a (e (i,t))) ?_ j
    intro r s t h
    apply ha
    rw [ye, ye, ye, ← map_mul, h]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  classical
  intro h1 h2 d hd T good _
  obtain ⟨m,hm⟩ := h1 d hd
  obtain ⟨n,hn⟩ := h2 d hd
  have tables (k : ℕ) : ∃ y : Fin (m*n) → T k, closure (Set.range y) = ⊤ ∧
      ∀ (p : ℕ) [Fact p.Prime] (a : Fin (m*n) → ZMod p),
        (∀ i j l, y i * y j = y l → a i + a j = a l) → ∀ i, a i = 0 := by
    obtain ⟨U,perf,gen,cov,c,hc⟩ := hm (T k) (good k).1 (good k).2
    obtain ⟨x,hx,rig⟩ := hn U perf gen cov
    exact conj_tuple U x hx rig c hc
  choose y gen lab using tables
  let tab (k : ℕ) : Set (Fin (m*n) × Fin (m*n) × Fin (m*n)) :=
    {t | y k t.1 * y k t.2.1 = y k t.2.2}
  have ev : ∃ᶠ k in atTop, ∃ S, tab k = S :=
    (Eventually.of_forall (fun k => ⟨tab k,rfl⟩)).frequently
  obtain ⟨S,hS⟩ := frequently_exists.mp ev
  obtain ⟨k,hk⟩ := hS.exists
  subst S
  obtain ⟨w,works⟩ := table_words (tab k) (lab k)
  refine ⟨m*n,w,fun j => ?_⟩
  obtain ⟨l,hl,he⟩ := hS.forall_exists_of_atTop j
  refine ⟨l,hl,works (T l) (y l) ?_ (gen l)⟩
  intro a b c h
  exact (show (a,b,c) ∈ tab l from he.symm ▸ h)

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R2
