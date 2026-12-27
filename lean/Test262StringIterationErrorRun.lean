import Test262IteratorLookup
import Test262StringInputs

/-! A borrowed iterator converts its actual receiver before allocating
a generator. An exception identifies either the intrinsic TypeError
or a thrown Test262Error through the final ordinary constructor read.
A counter observes effects on this same abrupt path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringIterationError
open Objects
open Strings.Iteration
open Values (Datum)
open StringScripts (World State getter)
open PrimitiveHome (key)

structure Program where
  count : Option (String × Datum)
  name : String
  fields : List (Key × StringScripts.Member)
  harness : Bool
  deriving Lean.ToExpr

def prepare (p : Program) : Option World := do
  let t ← match p.count with
    | none => some StringIteration.initial
    | some (name,_) => StringScripts.define name true (.simple (.atom (.datum (.number .posZero)))) StringIteration.initial
  StringScripts.define p.name true (.object p.fields) t

def matchesError (harness : Bool) (h : World) : Objects.Completion Cursor → Option World
  | .throwValue (.object i) => do
    if harness then
      let (.object 5,t) ← StringMutation.read h i (key "constructor") | none
      return t
    else none
  | .typeError => if harness then none else some h
  | _ => none

inductive Observed : Bool → World → Objects.Completion Cursor → World → Prop where
  | typeError : Observed false h .typeError h
  | raised : Get getter h i (key "constructor") (.object i) 3 (.normal (.object 5),t) →
      Observed true h (.throwValue (.object i)) t

theorem observed (ok : matchesError harness h c = some t) : Observed harness h c t := by
  cases c with
  | normal => cases ok
  | typeError => cases harness <;> cases ok;exact .typeError
  | throwValue v =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      cases harness with
      | false => cases ok
      | true =>
        obtain ⟨⟨v,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
        split at rest
        next _ eq => cases eq;cases rest;exact .raised (StringMutation.read_iff.mp read)
        next => cases rest

def counted (h : World) : Option (String × Datum) → Bool
  | none => true
  | some (name,d) => decide (h.extra.read name = some (.primitive d))

def execute (p : Program) : Option World := do
  let h ← prepare p
  let t ← IteratorLookup.borrow h
  let v ← t.extra.read p.name
  let (c,u) ← create StringCalls.ops t v
  matchesError p.harness u c

def check (p : Program) := match execute p with
  | some t => counted t p.count
  | none => false

def Verified (p : Program) :=
  ∃ h t v c u w, prepare p = some h ∧ IteratorLookup.Borrowed h t ∧
    t.extra.read p.name = some v ∧ Creates StringCalls.ops t v (c,u) ∧
    Observed p.harness u c w ∧
    (∀ name d, p.count = some (name,d) → w.extra.read name = some (.primitive d))

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next w hit =>
    obtain ⟨h,prep,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨t,lookup,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨v,value,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨c,u⟩,began,last⟩ := Assign.bind_some_iff.mp rest
    refine ⟨h,t,v,c,u,w,prep,IteratorLookup.borrowed lookup,value,
      creates_iff.mp began,observed last,?_⟩
    intro name d eq
    rw [eq] at ok
    exact of_decide_eq_true ok
  next => cases ok

end JsProof.Test262.StringIterationError
