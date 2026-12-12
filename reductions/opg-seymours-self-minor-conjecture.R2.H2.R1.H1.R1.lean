import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R1

/-!
# An induced matching with two finite neighborhood cores
Credit: @NoahWLono

Use the induced ray of the parent reduction. A tail with infinitely many
recurrent neighbors gives a complete minor by attaching consecutive intervals.
Otherwise we select teeth by their last contacts with the ray.

Independently of the ray, the open neighborhoods of some independent
subsequence of any sequence of distinct vertices have constant finite pairwise
intersection in a counterexample. An infinite limit core yields a half graph.
Persistent intersections outside the core give disjoint finite stars with
all pairs joined. Apply the resulting selection theorem on both sides of the
matching, keeping the separation along the ray. H1 is proved below. H2 is open.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1_H1_R1
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture
open OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1 (connected_interval outer_neighbour)

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V) (r : ℕ ↪ V)

/-- Infinitely many exterior vertices with cofinal contacts supply the centers
of pairwise adjacent disjoint connected sets. Each center gets a fresh interval
that touches every center up to and including itself. -/
theorem recurrent_centers (ray : ∀ n, G.Adj (r n) (r (n+1)))
    (x : ℕ ↪ V) (out : ∀ i, x i ∉ Set.range r)
    (recurs : ∀ i m, ∃ j ≥ m, G.Adj (x i) (r j)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  choose t hlow hit using recurs
  let b : ℕ → ℕ := Nat.rec 0 (fun n m => (Finset.range (n+1)).sup (fun i => t i m) + 1)
  have upper {i n : ℕ} (h : i ≤ n) : t i (b n) < b (n+1) :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => t k (b n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  have step (n : ℕ) : b n < b (n+1) := (hlow n _).trans_lt (upper le_rfl)
  have mono := strictMono_nat_of_lt_succ step
  let S (n : ℕ) := r '' Set.Ico (b n) (b (n+1))
  let D (n : ℕ) := {x n} ∪ S n
  have contact {i n : ℕ} (h : i ≤ n) : r (t i (b n)) ∈ S n :=
    ⟨_, ⟨hlow i _, upper h⟩, rfl⟩
  have off (i n : ℕ) : x i ∉ S n := by
    rintro ⟨j,_,hj⟩
    exact out i ⟨j,hj⟩
  have conn (n : ℕ) : (G.induce (D n)).Connected :=
    connected_induce_union
      (Connected.of_subsingleton (G := G.induce {x n})).preconnected
      (connected_interval G r ray _ _ (step n)).preconnected
      (Set.mem_singleton (x n)) (contact le_rfl) (hit n _)
  have dis {i j : ℕ} (h : i < j) : Disjoint (D i) (D j) := by
    apply Set.disjoint_left.mpr
    rintro z (hz|hz) (hw|hw)
    · exact h.ne (x.injective ((Set.mem_singleton_iff.mp hz).symm.trans
        (Set.mem_singleton_iff.mp hw)))
    · exact off i j ((Set.mem_singleton_iff.mp hz) ▸ hw)
    · exact off j i ((Set.mem_singleton_iff.mp hw) ▸ hz)
    · obtain ⟨u,⟨_,hu⟩,rfl⟩ := hz
      obtain ⟨v,⟨hv,_⟩,eq⟩ := hw
      rw [r.injective eq] at hv
      exact hu.not_ge ((mono.monotone (Nat.succ_le_of_lt h)).trans hv)
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat V
  refine ⟨fun v => D (f v),⟨fun _ => conn _,?_,?_⟩,Or.inr (Or.inl ?_)⟩
  · intro u v ne
    rcases lt_or_gt_of_ne (hf.ne ne) with h|h
    · exact dis h
    · exact (dis h).symm
  · intro u v edge
    rcases le_total (f u) (f v) with h|h
    · exact ⟨_, Or.inl rfl, _, Or.inr (contact h), hit (f u) _⟩
    · exact ⟨_, Or.inr (contact h), _, Or.inl rfl, (hit (f v) _).symm⟩
  · let n := f (r 0)
    exact ⟨r 0, x n, Or.inl rfl, _, Or.inr (contact (le_refl n)),
      fun e => out n ⟨_,e.symm⟩⟩

/-- A counterexample must have arbitrarily late last contacts with
exterior vertices on every induced ray. -/
theorem last_contacts (ray : ∀ n, G.Adj (r n) (r (n+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (N : ℕ) :
    ∃ i ≥ N, ∃ x ∉ Set.range r, G.Adj (r i) x ∧ ∀ j > i, ¬ G.Adj (r j) x := by
  classical
  let C : Set V := {x | x ∉ Set.range r ∧ ∀ m, ∃ j ≥ m, G.Adj x (r j)}
  have fin : C.Finite := by
    by_contra h
    let e := Set.Infinite.natEmbedding C h
    let x : ℕ ↪ V := ⟨fun i => (e i).val, fun _ _ a => e.injective (Subtype.ext a)⟩
    exact bad (recurrent_centers G r ray x (fun i => (e i).property.1)
      (fun i => (e i).property.2))
  obtain ⟨i,hi,x,hx,out,adj⟩ := outer_neighbour G bad r ray induced fin.toFinset N
  by_contra! later
  apply hx
  refine fin.mem_toFinset.mpr ⟨out,?_⟩
  intro m
  induction m with
  | zero => exact ⟨i+1, Nat.zero_le _, adj.symm⟩
  | succ m ih =>
    obtain ⟨j,hj,edge⟩ := ih
    by_cases h : N ≤ j
    · obtain ⟨k,hk,ek⟩ := later j h x out edge.symm
      exact ⟨k, Nat.succ_le_of_lt (lt_of_le_of_lt hj hk), ek.symm⟩
    · exact ⟨i+1,by omega,adj.symm⟩

end RayContacts

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture Filter

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V)

/-- Contracting the diagonal edges of a half graph yields a complete minor. -/
theorem pair_clique (a b : ℕ ↪ V) (apart : ∀ i j, a i ≠ b j)
    (link : ∀ i, G.Adj (a i) (b i))
    (clique : ∀ i j, i < j → G.Adj (a i) (b j)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let D (i : ℕ) := ({a i} : Set V) ∪ {b i}
  have conn (i : ℕ) : (G.induce (D i)).Connected :=
    connected_induce_union
      (Connected.of_subsingleton (G := G.induce {a i})).preconnected
      (Connected.of_subsingleton (G := G.induce {b i})).preconnected
      (Set.mem_singleton _) (Set.mem_singleton _) (link i)
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat V
  refine ⟨fun v => D (f v),⟨fun _ => conn _,?_,?_⟩,Or.inr (Or.inl ?_)⟩
  · intro u v ne
    apply Set.disjoint_left.mpr
    simp only [D, Set.mem_union, Set.mem_singleton_iff]
    rintro z (rfl|rfl) (e|e)
    · exact ne (hf (a.injective e))
    · exact apart _ _ e
    · exact apart _ _ e.symm
    · exact ne (hf (b.injective e))
  · intro u v edge
    rcases lt_or_gt_of_ne (hf.ne edge.ne) with h|h
    · exact ⟨a _, Or.inl rfl, b _, Or.inr rfl, clique _ _ h⟩
    · exact ⟨b _, Or.inr rfl, a _, Or.inl rfl, (clique _ _ h).symm⟩
  · exact ⟨a 0, a _, Or.inl rfl, b _, Or.inr rfl, apart _ _⟩

/-- Infinite Ramsey for an arbitrary relation on ordered pairs of indices. -/
theorem pair_ramsey (R : ℕ → ℕ → Prop) :
    ∃ p : ℕ ↪o ℕ, (∀ i j, i < j → R (p i) (p j)) ∨
      (∀ i j, i < j → ¬ R (p i) (p j)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have pick (P : ℕ → ℕ → Prop) (h : ∀ᶠ i in U, ∀ᶠ j in U, P i j) :
      ∃ p : ℕ ↪o ℕ, ∀ i j, i < j → P (p i) (p j) := by
    obtain ⟨g,_,hg⟩ := exists_seq_of_forall_finset_exists
      (fun i => ∀ᶠ j in U, P i j) (fun i j => i < j ∧ P i j) (by
        intro s hs
        apply Eventually.exists (f := (U : Filter ℕ))
        exact h.and ((eventually_all_finset s).mpr fun i hi =>
          ((eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)).and (hs i hi)))
    have mono : StrictMono g := fun i j hij => (hg i j hij).1
    exact ⟨OrderEmbedding.ofStrictMono g mono,fun i j hij => (hg i j hij).2⟩
  rcases U.em (fun i => ∀ᶠ j in U, R i j) with h|h
  · obtain ⟨p,hp⟩ := pick R h
    exact ⟨p,Or.inl hp⟩
  · obtain ⟨p,hp⟩ := pick (fun i j => ¬ R i j) (h.mono fun _ hi =>
      Ultrafilter.eventually_not.mpr hi)
    exact ⟨p,Or.inr hp⟩

theorem thin_independent (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (a : ℕ ↪ V) : ∃ p : ℕ ↪o ℕ, ∀ i j, i < j → ¬ G.Adj (a (p i)) (a (p j)) := by
  obtain ⟨p,h|h⟩ := pair_ramsey (fun i j => G.Adj (a i) (a j))
  · let x : ℕ ↪ V := ⟨fun n => a (p (2*n)), fun _ _ e => by
      have := p.injective (a.injective e)
      omega⟩
    let y : ℕ ↪ V := ⟨fun n => a (p (2*n+1)), fun _ _ e => by
      have := p.injective (a.injective e)
      omega⟩
    exfalso
    apply bad
    refine pair_clique G x y ?_ (fun i => h (2*i) (2*i+1) (by omega))
      (fun i j hij => h (2*i) (2*j+1) (by omega))
    intro i j he
    have e : 2*i = 2*j+1 := p.injective (a.injective he)
    omega
  · exact ⟨p,h⟩

end RayContacts

open Filter

namespace RayContacts

/-- Stabilize every finite initial segment of a sequence of sets.
A prescribed bound may grow arbitrarily fast along the subsequence. -/
theorem select_traces (A : ℕ → ℕ → Prop) (p : ℕ → ℕ) (hp : ∀ i, i ≤ p i) :
    ∃ F : Set ℕ, ∀ L : ℕ → ℕ, ∃ q : ℕ → ℕ, StrictMono (p ∘ q) ∧
      (∀ i, L i < p (q i) ∧ ∀ k ≤ L i, A (q i) k ↔ k ∈ F) ∧
      ∀ i j, i < j → ∀ k ≤ p (q i), A (q j) k ↔ k ∈ F := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F := {k | ∀ᶠ n in U, A n k}
  have st (k : ℕ) : ∀ᶠ n in U, A n k ↔ k ∈ F := by
    by_cases h : k ∈ F
    · exact (show ∀ᶠ n in U, A n k from h).mono fun _ ha => iff_of_true ha h
    · have hn : ∀ᶠ n in U, ¬ A n k := Ultrafilter.eventually_not.mpr h
      exact hn.mono fun _ ha => iff_of_false ha h
  have get (M : ℕ) : ∃ n, M < p n ∧ ∀ k ≤ M, A n k ↔ k ∈ F := by
    have all : ∀ᶠ n in U, ∀ k ∈ Set.Iic M, A n k ↔ k ∈ F :=
      (eventually_all_finite (Set.finite_Iic M)).mpr (fun k _ => st k)
    have hi : ∀ᶠ n in U, M < n := (eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n,hn,h⟩ := (hi.and all).exists
    exact ⟨n,hn.trans_le (hp n),h⟩
  choose t high eq using get
  refine ⟨F,fun L => ?_⟩
  let q : ℕ → ℕ := Nat.rec (t (L 0)) (fun i n => t (max (p n) (L (i+1))))
  have mono : StrictMono (p ∘ q) := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (le_max_left _ _) (high (max (p (q i)) (L (i+1))))
  refine ⟨q,mono,?_,?_⟩
  · rintro (_|i)
    · exact ⟨high _,eq _⟩
    · let M := max (p (q i)) (L (i+1))
      exact ⟨lt_of_le_of_lt (le_max_right _ _) (high M),
        fun k hk => eq M k (hk.trans (le_max_right _ _))⟩
  · rintro i (_|j) hij k hk
    · exact False.elim (Nat.not_lt_zero _ hij)
    · have h : p (q i) ≤ p (q j) := mono.monotone (Nat.le_of_lt_succ hij)
      exact eq (max (p (q j)) (L (j+1))) k (hk.trans (h.trans (le_max_left _ _)))

end RayContacts

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V) (r : ℕ ↪ V)

/-- In a counterexample every induced ray has independent exterior teeth with
strictly increasing last contacts. Apart from a fixed common finite set F,
their contacts lie in successive disjoint finite intervals of the ray. -/
theorem separated_contacts (ray : ∀ n, G.Adj (r n) (r (n+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) :
    ∃ (F : Set ℕ) (m : ℕ → ℕ) (y : ℕ ↪ V), F.Finite ∧ StrictMono m ∧
      (∀ i, y i ∉ Set.range r ∧ G.Adj (r (m i)) (y i) ∧
        (∀ k > m i, ¬ G.Adj (r k) (y i)) ∧
        ∀ k ∈ F, k < m i ∧ G.Adj (r k) (y i)) ∧
      ∀ i j, i < j → ¬ G.Adj (y i) (y j) ∧
        ∀ k ≤ m i, G.Adj (r k) (y j) ↔ k ∈ F := by
  classical
  choose p hp x out edge last using last_contacts G r ray induced bad
  have emb (q : ℕ → ℕ) (inc : StrictMono (p ∘ q)) : Function.Injective (x ∘ q) := by
    have ne {i j : ℕ} (h : i < j) : x (q i) ≠ x (q j) := by
      intro e
      exact last (q i) (p (q j)) (inc h) (e.symm ▸ edge (q j))
    intro i j h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact (ne h' h).elim
    · exact h'
    · exact (ne h' h.symm).elim
  obtain ⟨F,select⟩ := select_traces (fun n k => G.Adj (r k) (x n)) p hp
  have fin : F.Finite := by
    by_contra inf
    let e := Set.Infinite.natEmbedding F inf
    let t (i : ℕ) := (e i).val
    let a : ℕ ↪ V := ⟨fun i => r (t i),fun _ _ h => e.injective (Subtype.ext (r.injective h))⟩
    let L (j : ℕ) := (Finset.range (j+1)).sup t
    obtain ⟨q,inc,agree,_⟩ := select L
    let b : ℕ ↪ V := ⟨x ∘ q,emb q inc⟩
    have hit (i j : ℕ) (h : i ≤ j) : G.Adj (a i) (b j) :=
      ((agree j).2 (t i) (Finset.le_sup (f := t)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))).mpr (e i).property
    exact bad (pair_clique G a b (fun i j he => out (q j) ⟨t i,he⟩)
      (fun i => hit i i le_rfl) (fun i j h => hit i j h.le))
  obtain ⟨K,hK⟩ := fin.bddAbove
  obtain ⟨q,inc,agree,later⟩ := select (fun _ => K)
  let b : ℕ ↪ V := ⟨x ∘ q,emb q inc⟩
  obtain ⟨s,ind⟩ := thin_independent G bad b
  refine ⟨F, (p ∘ q) ∘ s, ⟨fun i => b (s i), b.injective.comp s.injective⟩,
    fin, inc.comp s.strictMono, ?_, ?_⟩
  · intro i
    refine ⟨out _,edge _,last _,fun k hk => ?_⟩
    exact ⟨lt_of_le_of_lt (hK hk) (agree (s i)).1,
      ((agree (s i)).2 k (hK hk)).mpr hk⟩
  · exact fun i j h => ⟨ind i j h,later _ _ (s.strictMono h)⟩

end RayContacts


open Filter SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V)

/-- Infinitely many common limit neighbors of an independent sequence
would give a half graph by diagonal selection. -/
theorem finite_core (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (a : ℕ ↪ V) (ind : ∀ i j, i < j → ¬ G.Adj (a i) (a j))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    {z : V | ∀ᶠ i in U, G.Adj (a i) z}.Finite := by
  classical
  let S := {z : V | ∀ᶠ i in U, G.Adj (a i) z}
  by_contra h
  let e := Set.Infinite.natEmbedding S h
  let x : ℕ ↪ V := ⟨fun i => (e i).val, fun _ _ hx => e.injective (Subtype.ext hx)⟩
  have frequent (j : ℕ) : ∀ᶠ i in U, G.Adj (a i) (x j) := (e j).property
  have apart (j i : ℕ) : x j ≠ a i := by
    intro he
    obtain ⟨k,hk,edge⟩ := (((eventually_gt_atTop i).filter_mono hU).and (frequent j)).exists
    rw [he] at edge
    exact ind i k hk edge.symm
  have get (n m : ℕ) : ∃ i > m, ∀ j ≤ n, G.Adj (a i) (x j) := by
    have all : ∀ᶠ i in U, ∀ j ∈ Set.Iic n, G.Adj (a i) (x j) :=
      (eventually_all_finite (Set.finite_Iic n)).mpr fun j _ => frequent j
    exact (((eventually_gt_atTop m).filter_mono hU).and all).exists
  choose t high hit using get
  let q : ℕ → ℕ := Nat.rec (t 0 0) (fun i m => t (i+1) m)
  have mono : StrictMono q := strictMono_nat_of_lt_succ fun i => high (i+1) (q i)
  let b : ℕ ↪ V := ⟨a ∘ q, a.injective.comp mono.injective⟩
  have link (i j : ℕ) (hij : i ≤ j) : G.Adj (x i) (b j) := by
    cases j with
    | zero => exact (hit 0 0 i hij).symm
    | succ j => exact (hit (j+1) (q j) i hij).symm
  exact bad (pair_clique G x b (fun i j => apart i (q j))
    (fun i => link i i le_rfl) (fun i j hij => link i j hij.le))

end RayContacts

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V)

/-- Disjoint stars with each earlier center seeing a leaf of each later
star yield a complete minor. Omitting the first star ensures properness. -/
theorem star_clique (a : ℕ → V) (S : ℕ → Finset V)
    (legs : ∀ i, ∀ z ∈ S i, G.Adj (a i) z)
    (dis : Pairwise fun i j => Disjoint (insert (a i) (S i : Set V))
      (insert (a j) (S j : Set V)))
    (cross : ∀ i j, i < j → ∃ z ∈ S j, G.Adj (a i) z) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let D (i : ℕ) := insert (a i) (S i : Set V)
  have center (i : ℕ) : a i ∈ D i := Set.mem_insert _ _
  have conn (i : ℕ) : (G.induce (D i)).Connected := by
    refine (connected_iff_exists_forall_reachable (G.induce (D i))).mpr ⟨⟨a i,center i⟩,?_⟩
    rintro ⟨z,hz⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact Reachable.refl _
    · apply Adj.reachable
      exact legs i z hz'
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat V
  refine ⟨fun v => D (f v + 1),⟨fun _ => conn _,?_,?_⟩,Or.inl ⟨a 0,?_⟩⟩
  · intro u v ne
    exact dis (fun eq => ne (hf (Nat.add_right_cancel eq)))
  · intro u v edge
    rcases lt_or_gt_of_ne (hf.ne edge.ne) with h|h
    · obtain ⟨z,hz,e⟩ := cross _ _ (Nat.succ_lt_succ h)
      exact ⟨_,center _,z,Set.mem_insert_of_mem _ hz,e⟩
    · obtain ⟨z,hz,e⟩ := cross _ _ (Nat.succ_lt_succ h)
      exact ⟨z,Set.mem_insert_of_mem _ hz,_,center _,e.symm⟩
  · intro v hv
    exact Set.disjoint_left.mp (dis (Nat.zero_ne_add_one (f v))) (center 0) hv

end RayContacts

open Filter SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

namespace RayContacts
variable {V : Type} [Countable V] (G : SimpleGraph V)

/-- If a typical pair of centers has a common neighbor outside the limit
set, use fresh such neighbors as the leaves of successive finite stars. -/
theorem fresh_stars (a : ℕ ↪ V) (ind : ∀ i j, i < j → ¬ G.Adj (a i) (a j))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (F : Set V)
    (off : ∀ z ∉ F, ∀ᶠ i in U, ¬ G.Adj (a i) z)
    (freq : ∀ᶠ i in U, ∀ᶠ j in U, ∃ z ∉ F, G.Adj (a i) z ∧ G.Adj (a j) z) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  have sep (i j : ℕ) : ¬ G.Adj (a i) (a j) := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact ind i j h
    · exact G.loopless.irrefl _
    · exact fun e => ind _ _ h e.symm
  let P (v : ℕ × Finset V) :=
    (∀ᶠ j in U, ∃ z ∉ F, G.Adj (a v.1) z ∧ G.Adj (a j) z) ∧
    ∀ z ∈ v.2, z ∉ F ∧ G.Adj (a v.1) z
  let R (v w : ℕ × Finset V) := v.1 < w.1 ∧
    (∀ z ∈ v.2, ¬ G.Adj (a w.1) z) ∧ ∃ z ∈ w.2, G.Adj (a v.1) z
  have step (s : Finset (ℕ × Finset V)) (hs : ∀ v ∈ s, P v) :
      ∃ w, P w ∧ ∀ v ∈ s, R v w := by
    have good : ∀ᶠ j in U, ∀ v ∈ s, v.1 < j ∧
        (∀ z ∈ v.2, ¬ G.Adj (a j) z) ∧ ∃ z ∉ F, G.Adj (a v.1) z ∧ G.Adj (a j) z := by
      apply (eventually_all_finset s).mpr
      intro v hv
      exact ((eventually_gt_atTop v.1).filter_mono hU).and
        (((eventually_all_finset v.2).mpr (fun z hz => off z ((hs v hv).2 z hz).1)).and
          (hs v hv).1)
    obtain ⟨j,hj,h⟩ := (freq.and good).exists
    choose z hz hv ha using fun v : s => (h v.val v.property).2.2
    let L := Finset.univ.image z
    refine ⟨(j,L),⟨hj,?_⟩,?_⟩
    · intro u hu
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨hz v,ha v⟩
    · intro v mem
      let t : s := ⟨v,mem⟩
      exact ⟨(h v mem).1,(h v mem).2.1,z t,Finset.mem_image_of_mem z (Finset.mem_univ t),hv t⟩
  obtain ⟨v,hv,hr⟩ := exists_seq_of_forall_finset_exists P R step
  let D (i : ℕ) := insert (a (v i).1) ((v i).2 : Set V)
  have dis {i j : ℕ} (h : i < j) : Disjoint (D i) (D j) := by
    obtain ⟨lt,miss,_⟩ := hr i j h
    apply Set.disjoint_left.mpr
    rintro z (rfl|h1) (he|h2)
    · exact lt.ne (a.injective he)
    · exact sep _ _ ((hv j).2 _ h2).2
    · exact sep _ _ (he ▸ ((hv i).2 _ h1).2)
    · exact miss _ h1 ((hv j).2 _ h2).2
  apply star_clique G (fun i => a (v i).1) (fun i => (v i).2)
    (fun i z hz => ((hv i).2 z hz).2) _ (fun i j h => (hr i j h).2.2)
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (fun h => dis h) (fun h => (dis h).symm)

/-- Every infinite list of distinct vertices in a countable counterexample
has an independent subsequence whose open neighborhoods form a sunflower
with finite core. No bound on degrees is required. -/
theorem neighborhood_sunflower (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B)
    (x : ℕ ↪ V) :
    ∃ (F : Set V) (s : ℕ ↪o ℕ), F.Finite ∧ ∀ i j, i < j →
      ¬ G.Adj (x (s i)) (x (s j)) ∧
      G.neighborSet (x (s i)) ∩ G.neighborSet (x (s j)) = F := by
  classical
  obtain ⟨b,ind⟩ := thin_independent G bad x
  let a : ℕ ↪ V := ⟨fun i => x (b i),x.injective.comp b.injective⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let F := {z : V | ∀ᶠ i in U, G.Adj (a i) z}
  have fin : F.Finite := finite_core G bad a ind U hu
  let M (i j : ℕ) := ∃ z ∉ F, G.Adj (a i) z ∧ G.Adj (a j) z
  have rare : ∀ᶠ i in U, ∀ᶠ j in U, ¬ M i j := by
    rcases U.em (fun i => ∀ᶠ j in U, M i j) with h|h
    · exact (bad (fresh_stars G a ind U hu F
        (fun z hz => Ultrafilter.eventually_not.mpr hz) h)).elim
    · exact h.mono (fun i hi => Ultrafilter.eventually_not.mpr hi)
  have all : ∀ᶠ i in U, ∀ z ∈ F, G.Adj (a i) z :=
    (eventually_all_finite fin).mpr (fun _ hz => hz)
  obtain ⟨q,hq,rel⟩ := exists_seq_of_forall_finset_exists
    (fun i => (∀ᶠ j in U, ¬ M i j) ∧ ∀ z ∈ F, G.Adj (a i) z)
    (fun i j => i < j ∧ ¬ M i j) (by
      intro s hs
      apply Eventually.exists (f := (U : Filter ℕ))
      exact (rare.and all).and ((eventually_all_finset s).mpr fun i hi =>
        ((eventually_gt_atTop i).filter_mono hu).and (hs i hi).1))
  have inc : StrictMono q := fun _ _ h => (rel _ _ h).1
  refine ⟨F,(OrderEmbedding.ofStrictMono q inc).trans b,fin,?_⟩
  intro i j h
  refine ⟨ind _ _ (inc h),Set.ext fun z => ⟨?_,?_⟩⟩
  · intro hz
    by_contra hF
    exact (rel i j h).2 ⟨z,hF,hz.1,hz.2⟩
  · exact fun hz => ⟨(hq i).2 z hz,(hq j).2 z hz⟩

end RayContacts

/-- Thin arbitrary sequences of vertices, without a bound on their degrees. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    (¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) →
    ∀ x : ℕ ↪ V, ∃ (F : Set V) (s : ℕ ↪o ℕ), F.Finite ∧ ∀ i j, i < j →
      ¬ G.Adj (x (s i)) (x (s j)) ∧
      G.neighborSet (x (s i)) ∩ G.neighborSet (x (s j)) = F

theorem H1_holds : H1 := by
  intro V _ G
  exact RayContacts.neighborhood_sunflower G

/-- The spine vertices and teeth induce just the matching. On each side
the full open neighborhoods have a common finite core with disjoint remainders.
Along the ray the teeth attach, outside a fixed finite initial set of contacts,
only in successive disjoint intervals ending at the matching positions. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ F : Finset V, let D (u v : V) := ∀ x ∉ F, x ≠ v → G.Adj u x → G.Adj v x
      WellFounded (fun b a : {x : V // x ∉ F} => D a b ∧ ¬ D b a)) →
    (∃ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) ∧
      ∃ (m : ℕ → ℕ) (y : ℕ ↪ V) (F : Set ℕ) (A D : Set V),
        StrictMono m ∧ F.Finite ∧ A.Finite ∧ D.Finite ∧
        (∀ i, y i ∉ Set.range r ∧ G.Adj (r (m i)) (y i) ∧
          (∀ k > m i, ¬ G.Adj (r k) (y i)) ∧
          ∀ k ∈ F, k < m i ∧ G.Adj (r k) (y i)) ∧
        ∀ i j, i < j →
          ¬ G.Adj (r (m i)) (r (m j)) ∧ ¬ G.Adj (y i) (y j) ∧
          ¬ G.Adj (r (m j)) (y i) ∧ ¬ G.Adj (r (m i)) (y j) ∧
          G.neighborSet (r (m i)) ∩ G.neighborSet (r (m j)) = A ∧
          G.neighborSet (y i) ∩ G.neighborSet (y j) = D ∧
          ∀ k ≤ m i, G.Adj (r k) (y j) ↔ k ∈ F) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem paired_cores (thin : H1) {V : Type} [Countable V] (G : SimpleGraph V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (x y : ℕ ↪ V) :
    ∃ (A D : Set V) (s : ℕ ↪o ℕ), A.Finite ∧ D.Finite ∧ ∀ i j, i < j →
      ¬ G.Adj (x (s i)) (x (s j)) ∧ ¬ G.Adj (y (s i)) (y (s j)) ∧
      G.neighborSet (x (s i)) ∩ G.neighborSet (x (s j)) = A ∧
      G.neighborSet (y (s i)) ∩ G.neighborSet (y (s j)) = D := by
  obtain ⟨A,s,hA,good⟩ := thin V G bad x
  let z : ℕ ↪ V := ⟨fun i => y (s i), y.injective.comp s.injective⟩
  obtain ⟨D,t,hD,more⟩ := thin V G bad z
  refine ⟨A,D,t.trans s,hA,hD,?_⟩
  intro i j hij
  obtain ⟨nx,ax⟩ := good _ _ (t.strictMono hij)
  obtain ⟨ny,dy⟩ := more i j hij
  exact ⟨nx,ny,ax,dy⟩

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.H1 := by
  rintro thin finish V _ _ G conn acc ⟨r,ray,ind,_⟩
  by_contra bad
  obtain ⟨F,m,y,hF,inc,att,sep⟩ := RayContacts.separated_contacts G r ray ind bad
  let x : ℕ ↪ V := ⟨fun i => r (m i), r.injective.comp inc.injective⟩
  obtain ⟨A,D,s,hA,hD,good⟩ := paired_cores thin G bad x y
  apply bad
  apply finish V G conn acc
  refine ⟨r,ray,ind,m ∘ s,⟨fun i => y (s i),y.injective.comp s.injective⟩,
    F,A,D,inc.comp s.strictMono,hF,hA,hD,fun i => att (s i),?_⟩
  intro i j hij
  obtain ⟨nx,ny,ax,dy⟩ := good i j hij
  have later := (sep _ _ (s.strictMono hij)).2
  refine ⟨nx,ny,(att (s i)).2.2.1 _ (inc (s.strictMono hij)),?_,ax,dy,later⟩
  intro e
  have mem := (later (m (s i)) le_rfl).mp e
  exact lt_irrefl _ ((att (s i)).2.2.2 _ mem).1

theorem reduced : H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.H1 :=
  main H1_holds

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1_H1_R1
