import Test262IteratorConcatSetup

/-!
The outer request evaluates only literal arguments. The builtin ignores
them even for return. An expected exception checks its constructor and
retains the state where it occurred for subsequent requests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)

abbrev Destiny := Option (Binding × String)

def deliver (s : State) (exit : Objects.Completion V) : Destiny → Option State
  | none => some s
  | some (b,x) => do
    let .normal v := exit | none
    assignLocal s b x v

def request (s : State) (q : Query) (dst : Destiny) (err : Option String) : Option State := do
  let old ← valid s q.owner
  let (fresh,exit,t) ← ask (actions s) old s.heap q.request
  guard (IteratorTrace.found t err exit)
  deliver {s with current := some fresh,heap := t} exit dst

def Requested (s z : State) (q : Query) (dst : Destiny) (err : Option String) :=
  ∃ old fresh exit t, valid s q.owner = some old ∧
    ask (actions s) old s.heap q.request = some (fresh,exit,t) ∧
    IteratorTrace.found t err exit = true ∧
    deliver {s with current := some fresh,heap := t} exit dst = some z

theorem request_iff {s q dst err z} : request s q dst err = some z ↔ Requested s z q dst err := by
  constructor
  · intro ok
    obtain ⟨old,found,rest⟩ := unpack ok
    obtain ⟨⟨fresh,exit,t⟩,ran,rest⟩ := unpack rest
    obtain ⟨_,yes,last⟩ := unpack rest
    exact ⟨_,_,_,_,found,ran,guarded yes,last⟩
  · rintro ⟨_,_,_,_,old,ran,yes,last⟩
    refine repack old (repack ran ?_)
    dsimp only
    rw [yes]
    exact last

theorem argument_independent (s : State) (q : Query) (args : List Datum) (dst : Destiny) (err : Option String) :
    request s {q with args := args} dst err = request s q dst err := rfl

theorem throws {s z q name} (ok : Requested s z q none (some name)) :
    ∃ old fresh exit, valid s q.owner = some old ∧
      Asked (actions s) old s.heap q.request fresh (exit,z.heap) ∧ z.current = some fresh ∧
      ((exit = .typeError ∧ name = "TypeError") ∨
       ∃ id ctor, exit = .throwValue (.object id) ∧ IteratorPlan.initial.extra.errors.lookup name = some ctor ∧
        Get IteratorTrace.call z.heap id (key "constructor") (.object id) z.heap.nodes.length
          (.normal (.object ctor),z.heap)) := by
  obtain ⟨old,fresh,exit,t,got,ran,valid,eq⟩ := ok
  cases eq
  refine ⟨_,_,exit,got,asked ran,rfl,?_⟩
  cases exit with
  | typeError => exact .inl ⟨rfl,Option.some.inj (of_decide_eq_true valid)⟩
  | throwValue v =>
    cases v with
    | object id =>
      obtain ⟨ctor,lookup,read⟩ := IteratorTrace.constructor_observed valid
      exact .inr ⟨_,_,rfl,lookup,read⟩
    | _ => cases valid
  | normal => cases valid

def different (s : State) (x y : String) : Option State := do
  let .object i ← localValue s.heap x | none
  let .object j ← localValue s.heap y | none
  guard (decide (i ≠ j))
  return s

def Different (s z : State) (x y : String) :=
  ∃ i j, localValue s.heap x = some (.object i) ∧ localValue s.heap y = some (.object j) ∧
    i ≠ j ∧ s = z

theorem different_iff {s x y z} : different s x y = some z ↔ Different s z x y := by
  constructor
  · intro ok
    obtain ⟨a,first,rest⟩ := unpack ok
    cases a with
    | object i =>
      obtain ⟨b,second,rest⟩ := unpack rest
      cases b with
      | object j =>
        obtain ⟨_,yes,eq⟩ := unpack rest
        exact ⟨_,_,first,second,of_decide_eq_true (guarded yes),Option.some.inj eq⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,_,first,second,differentIds,rfl⟩
    refine repack first (repack second ?_)
    dsimp only
    rw [decide_eq_true differentIds]
    rfl

def run (s : State) : Command → Option State
  | .classes => do return {s with heap := ← classes s.heap}
  | .counter b x n => assignLocal s b x (.primitive (.number n))
  | .object b x v =>
    let (i,h) := s.heap.allocate (IteratorFrom.result v)
    assignLocal {s with heap := h} b x (.object i)
  | .methods b x v =>
    let (i,t) := make s v
    assignLocal t b x (.object i)
  | .iterable b x =>
    let (i,t) := wrap s (.iterable x)
    assignLocal t b "iterable" (.object i)
  | .uninitialized => assignLocal s .mutable "iterator" .undef
  | .assign b x target => create s b x target
  | .request q dst err => request s q dst err
  | .same x k d => do
    guard (decide (IteratorTrace.read s.heap x k = some (.primitive d)))
    return s
  | .different x y => different s x y

def Step (s z : State) : Command → Prop
  | .assign b x target => Created s z b x target
  | .request q dst err => Requested s z q dst err
  | .same x k d => IteratorTrace.read s.heap x k = some (.primitive d) ∧ s = z
  | .different x y => Different s z x y
  | cmd => run s cmd = some z

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | assign => exact create_iff
  | request => exact request_iff
  | different => exact different_iff
  | same x k d =>
    constructor
    · intro ok
      obtain ⟨_,yes,eq⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded yes),Option.some.inj eq⟩
    · rintro ⟨hit,rfl⟩
      rw [run,decide_eq_true hit]
      rfl
  | _ => rfl
end JsProof.Test262.IteratorConcat
