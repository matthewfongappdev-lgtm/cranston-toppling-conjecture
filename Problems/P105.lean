import Mathlib

namespace P105

noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def stable (x : V → ℕ) : Prop :=
  ∀ v, x v < G.degree v

def fires (x y : V → ℕ) : Prop :=
  ∃ v, G.degree v ≤ x v ∧
    ∀ w, y w = (x w - (if w = v then G.degree v else 0)) +
      (if G.Adj v w then 1 else 0)

def settles (x y : V → ℕ) : Prop :=
  Relation.ReflTransGen (fires G) x y ∧ stable G y

/-- A finite legal stabilization gives the order-independent next position.
An endless cascade contributes zero further placements. -/
def continuation (x : V → ℕ) (next : (V → ℕ) → ℕ) : ℕ :=
  if h : ∃ y, settles G x y then next h.choose else 0

def remaining : ℕ → Bool → (V → ℕ) → ℕ
  | 0, _, _ => 0
  | fuel + 1, maxTurn, x =>
    let score := fun v : V =>
      continuation G (fun w => x w + if w = v then 1 else 0)
        (remaining fuel (!maxTurn))
    if h : (Finset.univ : Finset V).Nonempty then
      1 + (if maxTurn then Finset.univ.sup' h score else Finset.univ.inf' h score)
    else 0

/-- Capacity plus one includes the triggering move. An initially unstable
singleton ends immediately. True means Max starts. -/
def topplingNumber (maxStarts : Bool) : ℕ :=
  if stable G 0 then
    remaining G ((∑ v, (G.degree v - 1)) + 1) maxStarts 0
  else 0

/-! ### Firing and stabilization -/

lemma cont_cases (z : V → ℕ) (next : (V → ℕ) → ℕ) :
    continuation G z next = 0 ∨ ∃ y, settles G z y ∧ continuation G z next = next y := by
  unfold continuation
  split_ifs with h
  · exact Or.inr ⟨_, h.choose_spec, rfl⟩
  · exact Or.inl rfl

lemma eq_of_stable {z y : V → ℕ} (hz : stable G z)
    (h : Relation.ReflTransGen (fires G) z y) : y = z := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨v, hv, -⟩, -⟩
  · exact h.symm
  · exact absurd (hz v) (not_lt.mpr hv)

lemma cont_stable {z : V → ℕ} (hz : stable G z) (next : (V → ℕ) → ℕ) :
    continuation G z next = next z := by
  have h : ∃ y, settles G z y := ⟨z, Relation.ReflTransGen.refl, hz⟩
  unfold continuation
  rw [dif_pos h, eq_of_stable G hz h.choose_spec.1]

lemma fires_sum {x y : V → ℕ} (h : fires G x y) : ∑ w, y w = ∑ w, x w := by
  obtain ⟨v, hv, hy⟩ := h
  have h1 : ∑ w, (if G.Adj v w then 1 else 0) = G.degree v := by
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [Nat.cast_id]
    congr 1
    ext w
    simp
  have h2 : ∑ w, (x w - (if w = v then G.degree v else 0)) + G.degree v = ∑ w, x w := by
    have h3 : ∑ w, (if w = v then G.degree v else 0) = G.degree v := by simp
    conv_lhs => rw [← h3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · subst hw; omega
    · omega
  simp_rw [hy]
  rw [Finset.sum_add_distrib, h1, h2]

lemma settles_sum {x y : V → ℕ} (h : Relation.ReflTransGen (fires G) x y) :
    ∑ w, y w = ∑ w, x w := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [fires_sum G h, ih]

/-- Firing counts: the displacement is minus a Laplacian. -/
lemma firing_counts {x y : V → ℕ} (h : Relation.ReflTransGen (fires G) x y) :
    ∃ p : V → ℤ, ∀ w, (y w : ℤ) = x w - ∑ u ∈ G.neighborFinset w, (p w - p u) := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail y z _ h ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨v, hv, hz⟩ := h
    refine ⟨fun w => p w + if w = v then 1 else 0, fun w => ?_⟩
    have e1 : ∑ u ∈ G.neighborFinset w,
        ((p w + if w = v then (1 : ℤ) else 0) - (p u + if u = v then 1 else 0)) =
        ∑ u ∈ G.neighborFinset w, (p w - p u) +
          ((if w = v then (G.degree v : ℤ) else 0) - if G.Adj v w then 1 else 0) := by
      have e2 : ∑ u ∈ G.neighborFinset w, (if u = v then (1 : ℤ) else 0) =
          if G.Adj v w then 1 else 0 := by
        rw [Finset.sum_ite_eq']
        simp [SimpleGraph.adj_comm]
      have e3 : ∑ u ∈ G.neighborFinset w, (if w = v then (1 : ℤ) else 0) =
          if w = v then (G.degree v : ℤ) else 0 := by
        split_ifs with hw
        · subst hw; simp
        · simp
      rw [← e2, ← e3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [e1, hz w]
    have := hp w
    by_cases hw : w = v
    · subst hw
      simp only [if_true, SimpleGraph.irrefl, if_false]
      push_cast [Nat.cast_sub hv]
      linarith
    · simp only [hw, if_false]
      push_cast
      simp only [Nat.sub_zero]
      linarith

lemma stable_le {x : V → ℕ} (h : stable G x) (v : V) : x v ≤ G.degree v - 1 := by
  have := h v
  omega

lemma eq_cap {x : V → ℕ} (h : stable G x) (hs : ∑ v, x v = ∑ v, (G.degree v - 1)) (v : V) :
    x v = G.degree v - 1 :=
  (Finset.sum_eq_sum_iff_of_le fun v _ => stable_le G h v).1 hs v (Finset.mem_univ v)

/-- Lemma 1: a stable addition exists below capacity. -/
lemma exists_stable_add {x : V → ℕ} (h : stable G x)
    (hs : ∑ v, x v < ∑ v, (G.degree v - 1)) :
    ∃ v, stable G (fun w => x w + if w = v then 1 else 0) := by
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt hs
  refine ⟨v, fun w => ?_⟩
  have := h w
  by_cases hw : w = v
  · subst hw; simp only [if_true]; omega
  · simpa [hw] using this

/-! ### Lemma 2 -/

/-- The potential-theoretic core of Lemma 2. -/
lemma no_potential (hc : G.Connected) {a b : V} (hab : G.Adj a b)
    (hr : (G.deleteEdges {s(a, b)}).Reachable a b) (f : V → ℤ)
    (hf : ∀ w, ∑ u ∈ G.neighborFinset w, (f w - f u) =
      (if w = a then 1 else 0) - if w = b then 1 else 0) : False := by
  have hne : a ≠ b := hab.ne
  haveI : Nonempty V := ⟨a⟩
  obtain ⟨m, hm⟩ := Finite.exists_max f
  have hnn : ∀ w, f w = f m → ∀ u ∈ G.neighborFinset w, 0 ≤ f w - f u := by
    intro w hw u _
    have := hm u
    omega
  have hclosed : ∀ w, f w = f m → w ≠ a → ∀ u, G.Adj w u → f u = f m := by
    intro w hw hwa u hu
    have h1 := Finset.single_le_sum (hnn w hw) ((G.mem_neighborFinset w u).2 hu)
    rw [hf w, if_neg hwa] at h1
    have h2 := hm u
    split_ifs at h1 <;> omega
  have hb : f b ≠ f m := by
    intro h
    have h1 := Finset.sum_nonneg (hnn b h)
    rw [hf b] at h1
    simp [hne.symm] at h1
  have ha : f a = f m := by
    by_contra ha
    obtain ⟨w⟩ := hc.preconnected m a
    obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {v | f v = f m} rfl ha
    exact h2 (hclosed d.fst h1 (fun h => ha (h ▸ h1)) d.snd d.adj)
  obtain ⟨w⟩ := hr
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {v | f v = f m} ha hb
  have hd := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hd
  have hda : d.fst = a := by
    by_contra h
    exact h2 (hclosed d.fst h1 h d.snd hd.1)
  have hdb : d.snd ≠ b := by
    intro h
    apply hd.2
    rw [hda, h]
    rfl
  have hadj : G.Adj a d.snd := by
    have h := hd.1
    rwa [hda] at h
  have h3 : ∑ u ∈ ({b, d.snd} : Finset V), (f a - f u) ≤
      ∑ u ∈ G.neighborFinset a, (f a - f u) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl
      · exact hab
      · exact hadj
    · intro u hu _
      exact hnn a ha u hu
  rw [Finset.sum_pair hdb.symm, hf a] at h3
  simp only [if_true, if_neg hne] at h3
  have h4 := hm b
  have h5 := hm d.snd
  have h6 : f d.snd ≠ f m := h2
  omega

/-- Lemma 2: the ends of a non-bridge edge cannot both complete the position. -/
lemma not_both (hc : G.Connected) {a b : V} (hab : G.Adj a b)
    (hr : (G.deleteEdges {s(a, b)}).Reachable a b) {x y z : V → ℕ}
    (hs : ∑ v, x v + 1 = ∑ v, (G.degree v - 1))
    (hy : settles G (fun w => x w + if w = a then 1 else 0) y)
    (hz : settles G (fun w => x w + if w = b then 1 else 0) z) : False := by
  have hadd : ∀ c : V, ∑ w, (x w + if w = c then 1 else 0) = ∑ v, (G.degree v - 1) := by
    intro c
    rw [Finset.sum_add_distrib, ← hs]
    simp
  have ey := eq_cap G hy.2 ((settles_sum G hy.1).trans (hadd a))
  have ez := eq_cap G hz.2 ((settles_sum G hz.1).trans (hadd b))
  obtain ⟨p, hp⟩ := firing_counts G hy.1
  obtain ⟨q, hq⟩ := firing_counts G hz.1
  refine no_potential G hc hab hr (fun v => p v - q v) fun w => ?_
  have h1 := hp w
  have h2 := hq w
  rw [ey w] at h1
  rw [ez w] at h2
  have h3 : ∑ u ∈ G.neighborFinset w, ((p w - q w) - (p u - q u)) =
      ∑ u ∈ G.neighborFinset w, (p w - p u) - ∑ u ∈ G.neighborFinset w, (q w - q u) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h3]
  push_cast at h1 h2
  linarith

/-! ### Game values -/

/-- The value of placing at `v`. -/
def score (f : ℕ) (t : Bool) (x : V → ℕ) (v : V) : ℕ :=
  continuation G (fun w => x w + if w = v then 1 else 0) (remaining G f (!t))

lemma remaining_max [Nonempty V] (f : ℕ) (x : V → ℕ) :
    (∃ v, remaining G (f + 1) true x = 1 + score G f true x v) ∧
    ∀ v, 1 + score G f true x v ≤ remaining G (f + 1) true x := by
  have h : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have e : remaining G (f + 1) true x = 1 + Finset.univ.sup' h (score G f true x) := by
    rw [remaining]
    simp only [dif_pos h, if_true]
    rfl
  rw [e]
  constructor
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' h (score G f true x)
    exact ⟨v, by rw [hv]⟩
  · intro v
    exact Nat.add_le_add_left (Finset.le_sup' (score G f true x) (Finset.mem_univ v)) 1

lemma remaining_min [Nonempty V] (f : ℕ) (x : V → ℕ) :
    (∃ v, remaining G (f + 1) false x = 1 + score G f false x v) ∧
    ∀ v, remaining G (f + 1) false x ≤ 1 + score G f false x v := by
  have h : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have e : remaining G (f + 1) false x = 1 + Finset.univ.inf' h (score G f false x) := by
    rw [remaining]
    simp only [dif_pos h, Bool.false_eq_true, if_false]
    rfl
  rw [e]
  constructor
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' h (score G f false x)
    exact ⟨v, by rw [hv]⟩
  · intro v
    exact Nat.add_le_add_left (Finset.inf'_le (score G f false x) (Finset.mem_univ v)) 1

lemma remaining_exists [Nonempty V] (f : ℕ) (t : Bool) (x : V → ℕ) :
    ∃ v, remaining G (f + 1) t x = 1 + score G f t x v := by
  cases t
  · exact (remaining_min G f x).1
  · exact (remaining_max G f x).1

lemma remaining_one [Nonempty V] (t : Bool) (x : V → ℕ) : remaining G 1 t x = 1 := by
  obtain ⟨v, hv⟩ := remaining_exists G 0 t x
  rw [hv, score]
  rcases cont_cases G (fun w => x w + if w = v then 1 else 0) (remaining G 0 (!t)) with
    h | ⟨y, -, h⟩
  · rw [h]
  · rw [h, remaining]

lemma remaining_le [Nonempty V] (f : ℕ) : ∀ (t : Bool) (x : V → ℕ), remaining G f t x ≤ f := by
  induction f with
  | zero => intro t x; rw [remaining]
  | succ f ih =>
    intro t x
    obtain ⟨v, hv⟩ := remaining_exists G f t x
    rw [hv, score]
    rcases cont_cases G (fun w => x w + if w = v then 1 else 0) (remaining G f (!t)) with
      h | ⟨y, -, h⟩
    · rw [h]; omega
    · rw [h]; have := ih (!t) y; omega

lemma score_cases (f : ℕ) (t : Bool) (x : V → ℕ) (v : V) :
    score G f t x v = 0 ∨ ∃ y, stable G y ∧ ∑ w, y w = ∑ w, x w + 1 ∧
      score G f t x v = remaining G f (!t) y := by
  rcases cont_cases G (fun w => x w + if w = v then 1 else 0) (remaining G f (!t)) with
    h | ⟨y, hy, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨y, hy.2, ?_, h⟩
    rw [settles_sum G hy.1, Finset.sum_add_distrib]
    simp

/-- Lemma 3 in parity form: when an edge is not a bridge, Min makes the last placement. -/
lemma parity (hc : G.Connected) {a b : V} (hab : G.Adj a b)
    (hr : (G.deleteEdges {s(a, b)}).Reachable a b) (f : ℕ) :
    ∀ x, stable G x → ∑ v, x v + f + 1 = ∑ v, (G.degree v - 1) →
      Even (remaining G (f + 2) true x) ∧ Odd (remaining G (f + 2) false x) := by
  haveI : Nonempty V := ⟨a⟩
  induction f with
  | zero =>
    intro x hx hs
    constructor
    · obtain ⟨v, hv⟩ := exists_stable_add G hx (by omega)
      have h1 := (remaining_max G 1 x).2 v
      rw [score, cont_stable G hv, remaining_one] at h1
      have h2 := remaining_le G 2 true x
      have h3 : remaining G (0 + 2) true x = 2 := le_antisymm h2 h1
      rw [h3]
      exact even_two
    · have h0 : ∃ v, score G 1 false x v = 0 := by
        by_contra hcon
        have key : ∀ v, ∃ y, settles G (fun w => x w + if w = v then 1 else 0) y := by
          intro v
          rcases cont_cases G (fun w => x w + if w = v then 1 else 0)
            (remaining G 1 (!false)) with h | ⟨y, hy, -⟩
          · exact absurd ⟨v, h⟩ hcon
          · exact ⟨y, hy⟩
        obtain ⟨y, hy⟩ := key a
        obtain ⟨z, hz⟩ := key b
        exact not_both G hc hab hr (by omega) hy hz
      obtain ⟨v, hv⟩ := h0
      have h1 := (remaining_min G 1 x).2 v
      obtain ⟨u, hu⟩ := (remaining_min G 1 x).1
      have h3 : remaining G (0 + 2) false x = 1 := by
        show remaining G (1 + 1) false x = 1
        omega
      rw [h3]
      exact odd_one
  | succ f ih =>
    intro x hx hs
    constructor
    · obtain ⟨v, hv⟩ := exists_stable_add G hx (by omega)
      have h1 := (remaining_max G (f + 2) x).2 v
      have h2 : Odd (score G (f + 2) true x v) := by
        rw [score, cont_stable G hv]
        refine (ih _ hv ?_).2
        rw [Finset.sum_add_distrib]
        simp
        omega
      obtain ⟨u, hu⟩ := (remaining_max G (f + 2) x).1
      have h3 := h2.pos
      show Even (remaining G (f + 2 + 1) true x)
      rcases score_cases G (f + 2) true x u with h | ⟨y, hy, hys, h⟩
      · omega
      · rw [hu, h]
        exact odd_one.add_odd (ih y hy (by omega)).2
    · obtain ⟨u, hu⟩ := (remaining_min G (f + 2) x).1
      show Odd (remaining G (f + 2 + 1) false x)
      rcases score_cases G (f + 2) false x u with h | ⟨y, hy, hys, h⟩
      · rw [hu, h]; exact odd_one
      · rw [hu, h]
        exact odd_one.add_even (ih y hy (by omega)).1

/-- With a non-bridge edge, the Max-start value is even and the Min-start value is odd. -/
lemma toppling_parity (hc : G.Connected) {a b : V} (hab : G.Adj a b)
    (hr : (G.deleteEdges {s(a, b)}).Reachable a b) :
    Even (topplingNumber G true) ∧ Odd (topplingNumber G false) := by
  haveI : Nontrivial V := ⟨a, b, hab.ne⟩
  have h0 : stable G 0 := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have hC : 1 ≤ ∑ v, (G.degree v - 1) := by
    have h2 : 2 ≤ G.degree a := by
      obtain ⟨w⟩ := hr
      obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart {a} rfl hab.ne'
      have hd := d.adj
      rw [SimpleGraph.deleteEdges_adj] at hd
      have hda : d.fst = a := h1
      have hdb : d.snd ≠ b := by
        intro h
        apply hd.2
        rw [hda, h]
        rfl
      have hadj : G.Adj a d.snd := by
        have h := hd.1
        rwa [hda] at h
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hdb.symm]
      apply Finset.card_le_card
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases hu with rfl | rfl
      · exact hab
      · exact hadj
    calc 1 ≤ G.degree a - 1 := by omega
      _ ≤ _ := Finset.single_le_sum (f := fun v => G.degree v - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨f, hf⟩ : ∃ f, ∑ v, (G.degree v - 1) = f + 1 := ⟨_, (Nat.sub_add_cancel hC).symm⟩
  have := parity G hc hab hr f 0 h0 (by simp [hf])
  unfold topplingNumber
  rw [if_pos h0, if_pos h0, hf]
  exact this

theorem main_theorem (hc : G.Connected)
    (heq : topplingNumber G true = topplingNumber G false) :
    G.IsTree := by
  refine ⟨hc, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨h1, h2⟩ := toppling_parity G hc hab hr
  rw [heq] at h1
  exact (Nat.not_even_iff_odd.2 h2) h1

/-! ### Sanity lemmas -/

lemma top_degree (n : ℕ) (v : Fin n)
    [Fintype ((⊤ : SimpleGraph (Fin n)).neighborSet v)] :
    (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := by
  have h := SimpleGraph.complete_graph_degree v
  rw [Fintype.card_fin] at h
  convert h

lemma edge_value (t : Bool) : topplingNumber (⊤ : SimpleGraph (Fin 2)) t = 1 := by
  have h0 : stable (⊤ : SimpleGraph (Fin 2)) 0 := fun v => by
    rw [top_degree]; exact Nat.one_pos
  unfold topplingNumber
  rw [if_pos h0]
  have key : ∀ k, k = 1 → remaining (⊤ : SimpleGraph (Fin 2)) k t 0 = 1 := by
    rintro k rfl
    exact remaining_one _ t 0
  apply key
  simp [top_degree]

lemma hypotheses_satisfiable :
    ∃ H : SimpleGraph (Fin 2), H.Connected ∧
      topplingNumber H true = topplingNumber H false :=
  ⟨⊤, SimpleGraph.connected_top, by rw [edge_value, edge_value]⟩

lemma single_edge_values :
    topplingNumber (⊤ : SimpleGraph (Fin 2)) true = 1 ∧
    topplingNumber (⊤ : SimpleGraph (Fin 2)) false = 1 :=
  ⟨edge_value true, edge_value false⟩

lemma triangle_degree (v : Fin 3) [Fintype ((⊤ : SimpleGraph (Fin 3)).neighborSet v)] :
    (⊤ : SimpleGraph (Fin 3)).degree v = 2 := top_degree 3 v

/-- On the triangle the first two placements never end play. -/
lemma triangle_settles (v u : Fin 3) :
    ∃ y, settles (⊤ : SimpleGraph (Fin 3))
      (fun w => (if w = v then 1 else 0) + if w = u then 1 else 0) y := by
  by_cases h : v = u
  · subst h
    refine ⟨fun w => if w = v then 0 else 1, Relation.ReflTransGen.single ⟨v, ?_, ?_⟩, ?_⟩
    · rw [triangle_degree]; simp
    · intro w
      rw [triangle_degree]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw, Ne.symm hw]
    · intro w
      rw [triangle_degree]
      dsimp only
      split_ifs <;> omega
  · refine ⟨_, Relation.ReflTransGen.refl, fun w => ?_⟩
    rw [triangle_degree]
    by_cases hw : w = v
    · subst hw; simp [h]
    · simp only [hw, if_false]; split_ifs <;> omega

/-- If no first or second placement ends play, there are at least three placements. -/
lemma three_le [Nonempty V] (f : ℕ) (t : Bool)
    (h1 : ∀ v, stable G (fun w => if w = v then 1 else 0))
    (h2 : ∀ v u, ∃ y, settles G
      (fun w => (if w = v then 1 else 0) + if w = u then 1 else 0) y) :
    3 ≤ remaining G (f + 3) t 0 := by
  obtain ⟨v, hv⟩ := remaining_exists G (f + 2) t 0
  simp only [score, Pi.zero_apply, zero_add] at hv
  rw [cont_stable G (h1 v)] at hv
  obtain ⟨u, hu⟩ := remaining_exists G (f + 1) (!t) (fun w => if w = v then 1 else 0)
  have hex := h2 v u
  unfold score continuation at hu
  rw [dif_pos hex] at hu
  obtain ⟨z, hz⟩ := remaining_exists G f (!!t) hex.choose
  change 3 ≤ remaining G (f + 2 + 1) t 0
  rw [hv]
  change 3 ≤ 1 + remaining G (f + 1 + 1) (!t) (fun w => if w = v then 1 else 0)
  rw [hu, hz]
  omega

lemma triangle_bounds (t : Bool) :
    3 ≤ topplingNumber (⊤ : SimpleGraph (Fin 3)) t ∧
      topplingNumber (⊤ : SimpleGraph (Fin 3)) t ≤ 4 := by
  have h0 : stable (⊤ : SimpleGraph (Fin 3)) 0 := fun v => by
    rw [triangle_degree]; exact Nat.two_pos
  have e : topplingNumber (⊤ : SimpleGraph (Fin 3)) t =
      remaining (⊤ : SimpleGraph (Fin 3)) 4 t 0 := by
    unfold topplingNumber
    rw [if_pos h0]
    have key : ∀ k, k = 4 → remaining (⊤ : SimpleGraph (Fin 3)) k t 0 =
        remaining (⊤ : SimpleGraph (Fin 3)) 4 t 0 := by
      rintro k rfl
      rfl
    apply key
    simp [top_degree]
  rw [e]
  refine ⟨?_, remaining_le _ 4 t 0⟩
  refine three_le _ 1 t (fun v w => ?_) (fun v u => ?_)
  · rw [triangle_degree]
    dsimp only
    split_ifs <;> omega
  · obtain ⟨y, hy⟩ := triangle_settles v u
    exact ⟨y, by convert hy⟩

lemma triangle_values :
    topplingNumber (⊤ : SimpleGraph (Fin 3)) true = 4 ∧
    topplingNumber (⊤ : SimpleGraph (Fin 3)) false = 3 := by
  have hr : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Reachable 0 1 := by
    have h1 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Adj 0 2 := by
      rw [SimpleGraph.deleteEdges_adj]; simp
    have h2 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Adj 2 1 := by
      rw [SimpleGraph.deleteEdges_adj]; simp
    exact h1.reachable.trans h2.reachable
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := toppling_parity (⊤ : SimpleGraph (Fin 3))
    SimpleGraph.connected_top (a := 0) (b := 1) (by simp) hr
  have h1 := triangle_bounds true
  have h2 := triangle_bounds false
  omega

end
end P105
