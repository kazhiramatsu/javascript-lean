import Test262ClassLabelsAppend

/-!
The sequence of calls is executed in source order with a fixed native push. Each write preserves all earlier dense positions and the location of the inherited method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassLabels
open JsProof.Objects
open JsProof.Values (Text Number)
open GeneratorMeta (V key flag num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken textToken)

namespace Order
open Arrays (maxLength)
open Assign (indexKey)
open FunctionNew (deny)

def parent : Object :=
  {prototype := some 0,properties := [(key "push",.data (.object 6) true false true)]}

def world (s : State) : Heap Unit :=
  ⟨[{}, {prototype := some 0}, parent, s.array, TargetSuper.proto (some 0) 5,s.ctor,
    GeneratorMeta.fn 1 "push" 1],()⟩

def Invoke (s : State) (e : Item) :=
  Get deny (world s) 3 (key "push") (.object 3) 2 (.normal (.object 6),world s) ∧
    ArrayEnds.add (world s) 3 s.next s.next [e.value] =
      some (.normal (ArrayEnds.insert 3 s.next s.next [e.value]),world s)

structure Stable (s : State) : Prop extends Ready s where
  proto : s.array.prototype = some 2
  native : s.array.own (key "push") = none

theorem stable : Stable entry := ⟨initial,rfl,rfl⟩

variable {s : State} {items : List Item}

theorem resolve (h : Stable s) (bound : s.next < maxLength) (e : Item) : Invoke s e :=
  ⟨⟨_,.parent rfl h.native h.proto (.own rfl rfl),.data⟩,
    ArrayEnds.permitted (Nat.le_trans bound (by decide : maxLength ≤ ArraySearch.limit))⟩

theorem advance (h : Stable s) (bound : s.next < maxLength) (e : Item) : Stable (add s e) := by
  refine ⟨(step h.toReady bound e).ready,h.proto,?_⟩
  have ne : key "push" ≠ indexKey s.next := by
    intro eq
    have hit := Arrays.indexKey_parses bound
    rw [← eq] at hit
    cases hit
  have notLength : key "push" ≠ Assign.lengthKey := by decide
  change (nextArray s e).own _ = _
  rw [nextArray,Arrays.length_frame _ _ _ notLength,Arrays.length_frame _ _ _ notLength,
    nextData,Object.own_put_other _ ne]
  exact h.native

inductive Issued : State → List Item → Prop where
  | nil {s : State} : Stable s → Issued s []
  | cons {s : State} {e : Item} {es : List Item} : Stable s → Invoke s e → Step s e → Issued (add s e) es → Issued s (e::es)

theorem issued (ok : Stable s) (fits : s.next + items.length ≤ maxLength) :
    Issued s items := by
  induction items generalizing s with
  | nil => exact .nil ok
  | cons e es ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at fits
    have legal := Nat.le_trans (Nat.le_add_right _ _) fits
    exact .cons ok (resolve ok legal e) (step ok.toReady legal e)
      (ih (advance ok legal e) fits)

theorem count (s : State) (items : List Item) :
    (run s items).next = s.next + items.length := by
  induction items generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [run,ih,List.length_cons,Nat.add_succ,← Nat.succ_add]
    rfl

theorem Issued.preserved (go : Issued s items) {i} (lt : i < s.next) :
    (run s items).array.own (indexKey i) = s.array.own (indexKey i) := by
  induction go with
  | nil => rfl
  | cons _ _ effect _ ih =>
    rw [run,ih (Nat.lt_succ_of_lt lt)]
    exact effect.preserves i lt

theorem Issued.final (go : Issued s items) :
    Stable (run s items) ∧ Arrays.lengthOf (run s items).array =
      some (s.next + items.length,true) := by
  have endState : Stable (run s items) := by
    induction go with
    | nil h => exact h
    | cons _ _ _ _ ih => exact ih
  exact ⟨endState,by rw [← count];exact endState.len⟩

theorem split_run (s : State) (l r : List Item) :
    run s (l ++ r) = run (run s l) r := by
  induction l generalizing s with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append,run,run,ih]

/-- Every push writes its own position, including a field preceding
another declaration with the same static property key. -/
theorem retained (l : List Item) (e : Item) (r : List Item)
    (fits : (l ++ e :: r).length ≤ maxLength) :
    (run entry (l ++ e :: r)).array.own (indexKey l.length) = some (.fresh e.value) := by
  have initial : entry.next = 0 := rfl
  rw [List.length_append,List.length_cons,Nat.add_succ,← Nat.succ_add] at fits
  have legal : l.length < maxLength := Nat.le_trans (Nat.le_add_right _ _) fits
  have eq : (run entry l).next = l.length := by rw [count,initial,Nat.zero_add]
  have mid := (issued (items := l) stable (by
    rw [initial,Nat.zero_add]
    exact Nat.le_of_lt legal)).final.1
  have stop : (run entry l).next < maxLength := by rw [eq]; exact legal
  have stepHere := step mid.toReady stop e
  have after := issued (items := r) (advance mid stop e) (by
    change (run entry l).next + 1 + _ ≤ _
    rw [eq];exact fits)
  rw [split_run,run]
  have low : l.length < (add (run entry l) e).next := by
    change l.length < (run entry l).next + 1
    rw [eq];exact Nat.lt_succ_self _
  rw [after.preserved low]
  exact eq ▸ stepHere.present


def slot : Option Descriptor → Nat → List Item → Option Descriptor
  | current,_,[] => current
  | current,n,e::tail =>
      slot (if e.field then some (.fresh (num (n+1))) else current) (n+1) tail

theorem Issued.last_field (go : Issued s items) :
    (run s items).ctor.own (key "x") = slot (s.ctor.own (key "x")) s.next items := by
  induction go with
  | nil => rfl
  | @cons t e es _ _ action _ ih =>
    rw [run,slot,ih]
    cases h : e.field with
    | false => rw [action.block h]; rfl
    | true => rw [(action.field h).2]; rfl

end Order

end JsProof.Test262.ClassLabels
