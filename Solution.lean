module

public import FonDerFlaassV2.Main

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exact Fon-Der-Flaass bounds and balanced representations

We count unordered triples on a labelled vertex set. The covering hypergraph
in the literature is H below. Its complement F has a convenient local rule.
Both extrema concern graphs obtained from admissible orientations only.
The last two results concern equality with a complete multipartite shadow.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace FDFRecord

variable {N : ℕ}

/-- A loopless orientation with no opposite arcs and no induced directed
four-cycle. Both diagonals of a forbidden cycle must be absent in both directions. -/
def Admissible (G : Fin N → Fin N → Prop) : Prop :=
  ((∀ u, ¬ G u u) ∧ (∀ u v, G u v → ¬ G v u)) ∧
  ¬ ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G a b ∧ G b c ∧ G c d ∧ G d a ∧ ¬ G a c ∧ ¬ G c a ∧ ¬ G b d ∧ ¬ G d b

/-- Inside e there is no isolated vertex and each vertex has at most one
out-neighbour. Both tests use only arcs induced by e. -/
def Counted (G : Fin N → Fin N → Prop) (e : Finset (Fin N)) : Prop :=
  (∀ u ∈ e, ∃ v ∈ e, G u v ∨ G v u) ∧
  (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, G u v → G u w → v = w)

/-- The unordered three-element sets that satisfy the local rule. -/
def F (G : Fin N → Fin N → Prop) : Finset (Finset (Fin N)) :=
  (univ.powersetCard 3).filter (Counted G)

/-- The complementary triples. An isolated vertex or a vertex of out-degree
two suffices for membership. -/
def H (G : Fin N → Fin N → Prop) : Finset (Finset (Fin N)) :=
  (univ.powersetCard 3).filter (fun e => ¬ Counted G e)

/-- Twice the proposed maximum. Natural subtraction at n = 0 gives zero
in the first two cases, just as the outer factor does. -/
def B (N : ℕ) : ℕ :=
  let n := N / 3
  match N % 3 with
  | 0 => n ^ 2 * (5 * n - 3)
  | 1 => n * (5 * n ^ 2 + 2 * n - 1)
  | _ => n * (n + 1) * (5 * n + 2)

/-- Give the vertices labels in three disjoint sets, as equal in size as possible. -/
abbrev Split (N : ℕ) :=
  Fin N ≃ Fin ((N + 2) / 3) ⊕ (Fin ((N + 1) / 3) ⊕ Fin (N / 3))

/-- All arcs from the first class to the second, the second to the third
and the third to the first. There are no other arcs. -/
def cycle (e : Split N) (u v : Fin N) : Prop :=
  match e u, e v with
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inl _ => True
  | _, _ => False

/-- The exact upper bound on F and the corresponding lower bound on H
hold for every admissible orientation, including the empty one. -/
theorem exact_counts (G : Fin N → Fin N → Prop) (h : Admissible G) :
    2 * (F G).card ≤ B N ∧ N.choose 3 - B N / 2 ≤ (H G).card :=
  ⟨FonDerFlaassV2.fdf_exact_all_N N G h.1 h.2,
    FonDerFlaassV2.turan34_exact_all_N N G h.1 h.2⟩

/-- A balanced cyclic orientation simultaneously attains both bounds. -/
theorem cyclic_attainment (N : ℕ) :
    ∃ e : Split N, Admissible (cycle e) ∧ 2 * (F (cycle e)).card = B N ∧
      (H (cycle e)).card = N.choose 3 - B N / 2 :=
  by
  let e := FonDerFlaassV2.balancedSplit N
  refine ⟨e, ?_⟩
  have eqn : cycle e = FonDerFlaassV2.balanced N := by
    funext u v
    change cycle e u v = FonDerFlaassV2.cyclic e u v
    unfold cycle FonDerFlaassV2.cyclic
    rcases e u with u | u | u <;> rcases e v with v | v | v <;>
      simp [FonDerFlaassV2.part, FonDerFlaassV2.successor]
  rw [eqn]
  exact ⟨⟨FonDerFlaassV2.balanced_oriented N, FonDerFlaassV2.balanced_clean N⟩,
    FonDerFlaassV2.balanced_card N, FonDerFlaassV2.balanced_complement_card N⟩

/-- Every four distinct vertices contain an edge of H. -/
theorem covers_four (G : Fin N → Fin N → Prop) (h : Admissible G)
    (a b c d : Fin N) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    {a,b,c} ∈ H G ∨ {a,b,d} ∈ H G ∨ {a,c,d} ∈ H G ∨ {b,c,d} ∈ H G :=
  FonDerFlaassV2.complement_covers_four G h.1 h.2 a b c d hab hac had hbc hbd hcd

/-- For every positive real error the density of H is at least 4/9 minus
that error once N reaches the displayed threshold, which is at least 3. -/
theorem density (ε : ℝ) (hε : 0 < ε) (G : Fin N → Fin N → Prop)
    (h : Admissible G) (hN : 2 + ⌈2 / (3 * ε)⌉₊ ≤ N) :
    (4 : ℝ) / 9 - ε ≤ ((H G).card : ℝ) / (N.choose 3 : ℝ) :=
  FonDerFlaassV2.turan34_asymptotic_all_N ε hε N G hN h.1 h.2

/-- The two orientations are related by a vertex bijection preserving
and reflecting all arcs. -/
def ArcIso (G K : Fin N → Fin N → Prop) : Prop :=
  ∃ f : Fin N ≃ Fin N, ∀ u v, G u v ↔ K (f u) (f v)

/-- Isomorphism of the counted triple systems. Repetitions give sets of
size below three, so both membership tests then fail. -/
def TripleIso (G K : Fin N → Fin N → Prop) : Prop :=
  ∃ f : Fin N ≃ Fin N, ∀ x y z, ({x,y,z} ∈ F G ↔ {f x,f y,f z} ∈ F K)

/-- An admissible orientation attaining the maximum. -/
def Extremal (G : Fin N → Fin N → Prop) : Prop :=
  Admissible G ∧ 2 * (F G).card = B N

/-- From order four there are at least two extremal orientations up to isomorphism. -/
theorem distinct_orientations (hN : 4 ≤ N) :
    ∃ G K : Fin N → Fin N → Prop, Extremal G ∧ Extremal K ∧ ¬ ArcIso G K :=
  by
  obtain ⟨G, K, go, gc, ko, kc, ge, ke, ni⟩ :=
    FonDerFlaassV2.fdf_arc_nonuniqueness_all_N N hN
  exact ⟨G, K, ⟨⟨go, gc⟩, ge⟩, ⟨⟨ko, kc⟩, ke⟩, ni⟩

/-- From order nine the two orientations can have nonisomorphic triple systems. -/
theorem distinct_triples (hN : 9 ≤ N) :
    ∃ G K : Fin N → Fin N → Prop,
      Extremal G ∧ Extremal K ∧ ¬ ArcIso G K ∧ ¬ TripleIso G K :=
  by
  obtain ⟨G, K, go, gc, ko, kc, ge, ke, na, nt⟩ :=
    FonDerFlaassV2.fdf_triple_nonuniqueness_all_N N hN
  exact ⟨G, K, ⟨⟨go, gc⟩, ge⟩, ⟨⟨ko, kc⟩, ke⟩, na, nt⟩

/-- Forget the directions of arcs to get the shadow. -/
def Adj (G : Fin N → Fin N → Prop) (u v : Fin N) : Prop := G u v ∨ G v u

/-- In a complete multipartite shadow nonadjacent vertices have identical
neighbour sets. Conversely, this property makes nonadjacency an equivalence
relation when the graph is loopless, and its classes are the parts. -/
def Multipartite (G : Fin N → Fin N → Prop) : Prop :=
  ∀ x ∈ univ, ∀ y ∈ univ, ¬ Adj G x y → ∀ z ∈ univ, (Adj G x z ↔ Adj G y z)

/-- The set of non-neighbours of u, including u in a loopless graph. -/
def block (G : Fin N → Fin N → Prop) (u : Fin N) : Finset (Fin N) :=
  univ.filter fun v => ¬ Adj G u v

/-- A disjoint partition into three classes. Within each class all pairs
are nonadjacent, and every pair from different classes is adjacent.
The partition definition permits empty classes. -/
def Classes (G : Fin N → Fin N → Prop) (X Y Z : Finset (Fin N)) : Prop :=
  univ = X ∪ Y ∪ Z ∧ Disjoint X Y ∧ Disjoint (X ∪ Y) Z ∧
  (∀ u ∈ X, block G u = X) ∧ (∀ u ∈ Y, block G u = Y) ∧
  (∀ u ∈ Z, block G u = Z)

/-- A complete tripartite shadow whose part sizes differ by at most one.
The labelling puts the largest sizes first. It imposes no cyclic orientation. -/
def BalancedShadow (G : Fin N → Fin N → Prop) : Prop :=
  ∃ p : Fin N → Fin 3,
    (∀ i, (univ.filter fun v => p v = i).card = (N + 2 - i.val) / 3) ∧
    (∀ u v, Adj G u v ↔ p u ≠ p v)

/-- Redirect the outgoing arcs of x to exactly its former classmates
other than itself. The incoming arcs and all other pairs stay fixed. -/
def redirect (G : Fin N → Fin N → Prop) (X : Finset (Fin N)) (x u v : Fin N) : Prop :=
  if u = x then v ∈ X ∧ v ≠ x else if v = x then G u x else G u v

/-- A move from X to Y is allowed if x beats all of Y and loses to all
of Z. The quantifiers allow any ordering of the three classes. -/
def Move (G K : Fin N → Fin N → Prop) : Prop :=
  ∃ (X Y Z : Finset (Fin N)) (x : Fin N),
    (Classes G X Y Z ∧ x ∈ X ∧ (∀ y ∈ Y, G x y) ∧ (∀ z ∈ Z, G z x)) ∧
    K = redirect G X x

/-- Each permitted move preserves the entire labelled family of counted triples. -/
theorem move_preserves (G K : Fin N → Fin N → Prop) (h : Admissible G)
    (m : Move G K) : F K = F G :=
  by
  obtain ⟨X, Y, Z, x, hx, rfl⟩ := m
  exact FonDerFlaassV2.transferVertex_FDF_eq (X := X) (Y := Y) (Z := Z) (x := x) h.1 hx

/-- Every multipartite extremizer of order at least seven has a balanced
representation on the same vertices obtainable in zero, one or two moves. -/
theorem balance_in_two (hN : 7 ≤ N) (G : Fin N → Fin N → Prop)
    (he : Extremal G) (hm : Multipartite G) :
    ∃ K, (K = G ∨ Move G K ∨ ∃ L, Move G L ∧ Move L K) ∧
      Admissible K ∧ BalancedShadow K ∧ F K = F G :=
  by
  obtain ⟨K, p, steps, ko, kc, bp, tp, eq⟩ :=
    FonDerFlaassV2.balanced_representation_of_multipartite_extremizer hN G
      he.1.1 he.1.2 hm he.2
  exact ⟨K, steps, ⟨ko, kc⟩, ⟨p, bp, tp⟩, eq⟩

/-- A seven-vertex extremizer with class sizes 4, 2, 1 has no balanced
shadow initially or after any single allowed move. -/
theorem two_needed :
    ∃ (G : Fin 7 → Fin 7 → Prop) (X Y Z : Finset (Fin 7)),
      Extremal G ∧ Classes G X Y Z ∧ X.card = 4 ∧ Y.card = 2 ∧ Z.card = 1 ∧
      ¬ BalancedShadow G ∧ (∀ K, Move G K → ¬ BalancedShadow K) :=
  by
  obtain ⟨G, X, Y, Z, go, gc, parts, hx, hy, hz, ge, zero, one⟩ :=
    FonDerFlaassV2.two_moves_needed_at_7
  exact ⟨G, X, Y, Z, ⟨⟨go, gc⟩, ge⟩, parts, hx, hy, hz, zero, one⟩

end FDFRecord
