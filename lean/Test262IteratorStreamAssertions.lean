import Test262IteratorStreamConsume

/-!
The pinned assert.js compares equal array lengths and applies
SameValue componentwise. The only observed typeof result in this
grammar is boolean. An absent return on an array iterator is observed
through ordinary Get rather than an assumption about the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

def inspect (s : State) : Inspect → Option (V × State)
  | .expression e => normal s e
  | .typeOf e => do
    let (.primitive (.flag _),t) ← normal s e | none
    return (.primitive (.text (Assignments.ascii "boolean")),t)
  | .returnProp x => do
    let .object i ← IteratorTrace.localValue s.heap x | none
    let (.normal v,t) ← get (call s.env) s.heap i returnKey (.object i) s.heap.nodes.length | none
    guard (!(data t).invalid)
    return (v,{s with heap := t})

theorem return_observed {s z x v} (ok : inspect s (.returnProp x) = some (v,z)) :
    ∃ i, IteratorTrace.localValue s.heap x = some (.object i) ∧
      Get (call s.env) s.heap i returnKey (.object i) s.heap.nodes.length (.normal v,z.heap) := by
  obtain ⟨a,ref,rest⟩ := unpack ok
  cases a with
  | object i =>
    obtain ⟨⟨exit,t⟩,got,rest⟩ := unpack rest
    cases exit with
    | normal v =>
      obtain ⟨_,_,eq⟩ := unpack rest
      cases eq
      exact ⟨i,ref,get_iff.mpr got⟩
    | _ => cases rest
  | _ => cases rest

def same (s : State) (a : Inspect) (e : Leaf) : Option State := do
  let (actual,t) ← inspect s a
  let expected ← value t.heap [] e
  guard (decide (actual = expected))
  return t

def Same (s t : State) (a : Inspect) (e : Leaf) : Prop :=
  ∃ v, inspect s a = some (v,t) ∧ value t.heap [] e = some v

theorem same_iff {s a e t} : same s a e = some t ↔ Same s t a e := by
  constructor
  · intro ok
    obtain ⟨⟨v,u⟩,eval,rest⟩ := unpack ok
    obtain ⟨expected,got,rest⟩ := unpack rest
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    cases of_decide_eq_true (guarded yes)
    exact ⟨v,eval,got⟩
  · rintro ⟨v,hit,got⟩
    have yes : (guard (decide (v = v)) : Option Unit) = some () := by
      rw [decide_eq_true rfl];rfl
    exact repack hit (repack got (repack yes rfl))

def arrayResult (s : State) (build : Bool) (e : Expr) : Option (ObjectId × State) := do
  let (.object i,t) ← normal s e | none
  if build then
    let (id,h) ← arrayFrom t.env t.heap i
    return (id,{t with heap := h})
  else return (i,t)

def compare (s : State) (build : Bool) (e : Expr) (expected : List Leaf) : Option State := do
  let (id,t) ← arrayResult s build e
  let xs ← expected.mapM (value t.heap [])
  guard (decide (readArray t.heap id = some xs))
  return t

def Compared (s t : State) (build : Bool) (e : Expr) (expected : List Leaf) : Prop :=
  ∃ id xs, arrayResult s build e = some (id,t) ∧
    expected.mapM (value t.heap []) = some xs ∧ readArray t.heap id = some xs

theorem compare_iff {s t build e expected} :
    compare s build e expected = some t ↔ Compared s t build e expected := by
  constructor
  · intro ok
    obtain ⟨⟨id,u⟩,ready,rest⟩ := unpack ok
    obtain ⟨xs,read,rest⟩ := unpack rest
    obtain ⟨_,hit,eq⟩ := unpack rest
    cases eq
    exact ⟨_,_,ready,read,of_decide_eq_true (guarded hit)⟩
  · rintro ⟨id,xs,ready,read,hit⟩
    have yes : (guard (decide (readArray t.heap id = some xs)) : Option Unit) = some () := by
      rw [decide_eq_true hit];rfl
    exact repack ready (repack read (repack yes rfl))

def matchesError (expected : Bool) : Objects.Completion V → Bool
  | .typeError => expected
  | .normal _ => !expected
  | .throwValue _ => false

def observe (s : State) (e : Expr) (expected : Bool) : Option State := do
  let (env,exit,t) ← evaluate s e
  guard (matchesError expected exit)
  return ⟨env,t⟩

def Observed (s z : State) (e : Expr) (expected : Bool) : Prop :=
  ∃ exit, Evaluated s e (z.env,exit,z.heap) ∧ matchesError expected exit = true

theorem observe_iff {s e expected z} :
    observe s e expected = some z ↔ Observed s z e expected := by
  constructor
  · intro ok
    obtain ⟨⟨env,exit,h⟩,ran,rest⟩ := unpack ok
    obtain ⟨_,hit,eq⟩ := unpack rest
    cases eq
    exact ⟨exit,eval_iff.mp ran,guarded hit⟩
  · rintro ⟨exit,ran,hit⟩
    have yes : (guard (matchesError expected exit) : Option Unit) = some () := by rw [hit];rfl
    exact repack (eval_iff.mpr ran) (repack yes rfl)
end JsProof.Test262.IteratorStream
