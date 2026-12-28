import Test262IteratorConcatRead

/-!
Callbacks keep their original receiver. Return values can reference
an older object or create a result with a throwing getter. A nested
request can only target the current, already executing helper.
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

def custom (h : Memory) (x : String) : Option Memory := do
  guard (localValue h x).isNone
  let ctor ← IteratorPlan.initial.extra.errors.lookup "Error"
  let (.normal parent,t) ← ClassDefinition.select
    {IteratorShape.heritage with constructor := fun id => id == ctor} h (.object ctor) | none
  let (id,u) := IteratorShape.makeClass t parent
  return setLocal u x false (.object id)

def classes (h : Memory) : Option Memory := do
  let t ← custom h "ReturnCalledError"
  custom t "ValueGetterError"

def raise (h : Memory) (x : String) : Option Response := do
  if let some (.object ctor) := localValue h x then
    let (i,t) ← IteratorTrace.instanceOf h ctor
    return (.throwValue (.object i),t)
  let r := IteratorTrace.raise h x
  guard (!(data r.2).invalid)
  return r

def getter (h : Memory) (onDone first : Bool) (err : String) (d : Datum) : Response :=
  let (id,t) := IteratorTrace.insert h (.action ⟨none,.raise err⟩)
  let a := (if onDone then doneKey else valueKey,Descriptor.accessor (some id) none true true)
  let b := (if onDone then valueKey else doneKey,Descriptor.fresh (.primitive d))
  IteratorTrace.allocate t {prototype := some root,properties := if first then [a,b] else [b,a]}

def interpret (h : Memory) : Payload → Option Response
  | .plain v => some (.normal (.primitive v),h)
  | .reference x => do return (.normal (← localValue h x),h)
  | .empty => some (IteratorTrace.allocate h {prototype := some root})
  | .result done value =>
    let rest := match value with
      | none => []
      | some v => [(valueKey,Descriptor.fresh (.primitive v))]
    some (IteratorTrace.allocate h {prototype := some root,properties := (doneKey,.fresh (flag done))::rest})
  | .getter b order e d => some (getter h b order e d)
  | .raise x => raise h x

def reenter (current : Option Session) (h : Memory) (q : Request) : Option Response := do
  let s ← current
  guard (decide (localValue h "iterator" = some (.object s.id)))
  guard (decide (staticRead h s.id (property q) = some (.object (byRequest q))))
  let .executing := h.extra.phase | none
  Iteration.Helper.immediate root h q

theorem reentered {current h q out} (ok : reenter current h q = some out) :
    ∃ s, current = some s ∧ localValue h "iterator" = some (.object s.id) ∧
      (∀ call, Get call h s.id (property q) (.object s.id) h.nodes.length
        (.normal (.object (byRequest q)),h)) ∧
      h.extra.phase = .executing ∧ out = (.typeError,h) ∧
      ∀ ops, Iteration.Concat.Resumed ops root s.pending h q (s.pending,out) := by
  obtain ⟨s,hit,rest⟩ := unpack ok
  obtain ⟨_,valid,rest⟩ := unpack rest
  obtain ⟨_,method,rest⟩ := unpack rest
  refine ⟨s,hit,of_decide_eq_true (guarded valid),
    IteratorPlan.static_get (of_decide_eq_true (guarded method)),?_⟩
  cases state : h.extra.phase <;> rw [state] at rest
  case executing =>
    change Iteration.Helper.immediate root h q = some out at rest
    rw [Iteration.Helper.immediate,state] at rest
    cases rest
    exact ⟨rfl,rfl,fun _ => .busy state⟩
  all_goals cases rest

def perform (current : Option Session) (h : Memory) (args : List V) (f : Fn) : Option Response := do
  let t ← bump h f.increment
  if let some n := f.arity then guard (IteratorArguments.arity args n)
  if let some q := f.nested then return ← reenter current t q
  interpret t f.outcome

theorem no_arguments {current h args inc q p out}
    (ok : perform current h args ⟨inc,some 0,q,p⟩ = some out) :
    args = [] ∧ ∃ t, bump h inc = some t := by
  obtain ⟨t,changed,rest⟩ := unpack ok
  obtain ⟨_,yes,_⟩ := unpack rest
  exact ⟨IteratorArguments.no_arguments.mp (guarded yes),t,changed⟩

inductive Code where
  | operation (fn : Fn)
  | iterable (target : String)
  | known (id : ObjectId)

structure State where
  heap : Memory := initial
  entries : List (ObjectId × ObjectId × Code) := []
  current : Option Session := none

def callback (s : State) (fn : ObjectId) (self : V) (args : List V) (h : Memory) : Option Response := do
  let .object i := self | none
  if let some (owner,code) := s.entries.lookup fn then
    guard (decide (i = owner))
    match code with
    | .operation f => return ← perform s.current h args f
    | .iterable x => return (.normal (← localValue h x),h)
    | .known id => return (.normal (.object id),h)
  let .action ⟨none,.raise e⟩ ← (data h).methods.lookup fn | none
  guard args.isEmpty
  raise h e

def actions (s : State) : Actions :=
  ⟨fun h id => (s.entries.lookup id).isSome || (IteratorInner.methodEffects.known h id),
    callback s⟩

theorem callback_checked {s fn i args h owner f out}
    (body : s.entries.lookup fn = some (owner,Code.operation f))
    (ok : callback s fn (.object i) args h = some out) :
    i = owner ∧ perform s.current h args f = some out := by
  unfold callback at ok
  rw [body] at ok
  obtain ⟨_,yes,rest⟩ := unpack ok
  exact ⟨of_decide_eq_true (guarded yes),rest⟩
end JsProof.Test262.IteratorConcat
