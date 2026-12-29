import ObjectTypedSorted

/-! Default CompareTypedArrayElements (ECMA-262 §23.2.4.7). The comparator
may be invoked on an implementation-defined schedule. Its key domain covers
all collected occurrences. A fallback, including a user conversion with
effects, is unreachable on every permitted finite schedule. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.TypedArrays.Order
open Values
open ArraySort (Keyer SortKey Entry decorate)

abbrev Query := Value × Value
abbrev Access (S : Type) := S → Query → Option (Bool × S)

def check {S : Type} (k : Keyer) (fallback : Access S) (s : S) (q : Query) : Option (Bool × S) :=
  match k q.1,k q.2 with
  | some x,some y => some (ArraySort.le x y,s)
  | _,_ => fallback s q

def compareAll {S : Type} (k : Keyer) (fallback : Access S) : S → List Query → Option (List Bool × S)
  | s,[] => some ([],s)
  | s,q::qs => do
    let (answer,h) ← check k fallback s q
    let (out,t) ← compareAll k fallback h qs
    return (answer::out,t)

def Allowed (xs : List Datum) (qs : List Query) :=
  ∀ q ∈ qs, q.1 ∈ xs.map Value.primitive ∧ q.2 ∈ xs.map Value.primitive

theorem bound {k : Keyer} {vs : List Value} {entries : List Entry} {n : Nat} {x : Value}
    (built : decorate k n vs = some entries) (inside : x ∈ vs) : ∃ key, k x = some key := by
  induction vs generalizing n entries with
  | nil => cases inside
  | cons v vs ih =>
    cases found : k v with
    | none => rw [decorate,found] at built;cases built
    | some key =>
      cases inside with
      | head => exact ⟨_,found⟩
      | tail _ tail =>
        cases more : decorate k (n+1) vs with
        | none =>
          rw [decorate,found] at built
          dsimp only [Bind.bind,Option.bind] at built
          rw [more] at built
          cases built
        | some step => exact ih more tail

theorem schedule {k : Keyer} {xs ys : List Datum} {qs : List Query}
    (sorted : InOrder k xs ys) (queries : Allowed xs qs) :
    ∃ answers, ∀ (S : Type) (fallback : Access S) (s : S),
      compareAll k fallback s qs = some (answers,s) := by
  obtain ⟨input,_,built,_⟩ := sorted
  induction qs with
  | nil => exact ⟨[],fun _ _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨x,left⟩ := bound built (queries _ (.head _)).1
    obtain ⟨y,right⟩ := bound built (queries _ (.head _)).2
    obtain ⟨answers,tail⟩ := ih (fun r hr => queries r (.tail _ hr))
    refine ⟨ArraySort.le x y::answers,?_⟩
    intro S fallback s
    rw [compareAll,check,left,right]
    dsimp only [Bind.bind,Option.bind]
    rw [tail]
    rfl

end JsProof.Objects.TypedArrays.Order
