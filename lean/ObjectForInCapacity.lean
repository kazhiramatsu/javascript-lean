import ObjectForInExact

/-!
A finite execution bound for arbitrary linked, acyclic ordinary
heaps. The shared ordinary-search theorem supplies a path all the way
to the null prototype by searching for a symbol outside every node's
finite own-key set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object}

def bound (measure : Object → Nat) (h : Heap S) : Nat → Nat
  | 0 => 0
  | n+1 => bound measure h n + ((h.node n).map measure).getD 0

def allowance (measure : Object → Nat) (h : Heap S) := bound measure h h.nodes.length

theorem covered (node : h.node i = some o) (measure : Object → Nat) :
    measure o ≤ allowance measure h := by
  suffices ∀ n, i < n → measure o ≤ bound measure h n from this _ (Heap.node_lt node)
  intro n
  induction n with
  | zero => intro lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro lt
    rw [bound]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | prior
    · rw [node]
      exact Nat.le_add_left _ _
    · exact Nat.le_trans (ih prior) (Nat.le_add_right _ _)

def width (o : Object) := (names o).length

def capacity (h : Heap S) := allowance width h + 1

def budget (h : Heap S) := capacity h * h.nodes.length + 1

/-- A fresh symbol is used only in the termination proof. It is never
allocated or read by the evaluator. Searching for it must reach null. -/
def symbolWidth : List Key → Nat
  | [] => 0
  | .string _ :: keys => symbolWidth keys
  | .symbol id :: keys => symbolWidth keys + (id+1)

theorem symbol_below {k : Nat} {ks : List Key} (inside : Key.symbol k ∈ ks) :
    k < symbolWidth ks := by
  induction ks with
  | nil => cases inside
  | cons key tail ih =>
    rw [List.mem_cons] at inside
    cases key with
    | string s =>
      exact ih (inside.resolve_left (by intro eq; cases eq))
    | symbol id =>
      rw [symbolWidth]
      rcases inside with eq | rest
      · cases eq; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
      · exact Nat.lt_of_lt_of_le (ih rest) (Nat.le_add_right _ _)

def ceiling (o : Object) := symbolWidth o.creationOrder

def unused (h : Heap S) := Key.symbol (allowance ceiling h)

theorem absent (node : h.node i = some o) : o.own (unused h) = none := by
  cases own : o.own (unused h) with
  | none => rfl
  | some d =>
    have present := (o.mem_creationOrder (unused h)).mpr (by rw [own]; rfl)
    have large : allowance ceiling h < ceiling o := symbol_below present
    exact False.elim (Nat.not_le_of_lt large (covered node ceiling))

theorem to_null (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid (some i)) :
    Search h i (unused h) h.nodes.length none := by
  obtain ⟨hit,searched⟩ := search_total (unused h) linked acyclic valid (Nat.le_refl _)
  cases hit with
  | none => exact searched
  | some pair =>
    obtain ⟨id,d⟩ := pair
    obtain ⟨obj,node,found⟩ := searched.owner
    rw [absent node] at found
    cases found

end JsProof.Objects.ForIn
