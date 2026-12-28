import Test262IteratorNestedSetup

/-!
Keep exception identity and binding order separate. The helper keeps
its saved outer and inner frames between requests. Requesting return
again after completion cannot repeat any counter update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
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
open IteratorFrom (ObjectResult)
open IteratorInner (Mapper extend methodEffects)
open IteratorTrace (Action Member insert bump action)

open IteratorBox.Driver (ask asked core)

abbrev State := Ready

def assign (h : Memory) (name : String) (v : V) : Option Memory := do
  guard (localValue h name).isNone
  return setLocal h name true v

def field (i : ObjectId) (name : String) (h : Memory) : Option Memory := do
  let v ← staticRead h i (key name)
  assign h name v

theorem read_field {i name h z} (ok : field i name h = some z) (call : Calls Cell) :
    ∃ v, Get call h i (key name) (.object i) h.nodes.length (.normal v,h) ∧
      assign h name v = some z := by
  obtain ⟨v,read,bound⟩ := unpack ok
  exact ⟨v,IteratorPlan.static_get read call,bound⟩

def bindResult (h : Memory) (i : ObjectId) : Bind → Option Memory
  | .discard => some h
  | .named => assign h "result" (.object i)
  | .unpack true => do field i "done" (← field i "value" h)
  | .unpack false => do field i "value" (← field i "done" h)

def request (s : State) (q : Request) (b : Bind) : Option State := do
  let (.normal (.object i),t) ← ask s.1 s.2.2 s.2.1 q | none
  return (s.1,s.2.1,← bindResult t i b)

def Requested (s z : State) (q : Request) (b : Bind) :=
  ∃ i t u, ask s.1 s.2.2 s.2.1 q = some (.normal (.object i),t) ∧
    bindResult t i b = some u ∧ z = (s.1,s.2.1,u)

theorem request_iff {s q b z} : request s q b = some z ↔ Requested s z q b := by
  constructor
  · intro ok
    obtain ⟨⟨exit,t⟩,hit,rest⟩ := unpack ok
    cases exit with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨u,bound,eq⟩ := unpack rest
        cases eq
        exact ⟨i,t,u,hit,bound,rfl⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨_,_,_,hit,bound,rfl⟩
    exact repack hit (repack bound rfl)

theorem repeated_return {s t z : State} {f : IteratorTrace.Frame}
    (first : Requested s t .leave .discard)
    (second : Requested t z .leave .discard)
    (active : (data s.2.2).frames.lookup s.2.1 = some f)
    (available : f.phase ≠ .executing) :
    (data z.2.2).locals = (data t.2.2).locals := by
  obtain ⟨i,h,u,one,bound,rfl⟩ := first
  cases bound
  obtain ⟨j,k,w,two,bound,rfl⟩ := second
  cases bound
  obtain ⟨_,saved,closed⟩ := IteratorTrace.complete_after_return (asked one).2.1 active available
  exact (IteratorTrace.completed_stays (asked two).2.1 saved closed).1

def error (s : State) (name : String) : Option State := do
  let (exit,t) ← ask s.1 s.2.2 s.2.1 .next
  guard (IteratorTrace.found t (some name) exit)
  return (s.1,s.2.1,t)

def Raises (s z : State) (name : String) :=
  ∃ exit t, ask s.1 s.2.2 s.2.1 .next = some (exit,t) ∧
    IteratorTrace.found t (some name) exit = true ∧ z = (s.1,s.2.1,t)

theorem error_iff {s name z} : error s name = some z ↔ Raises s z name := by
  constructor
  · intro ok
    obtain ⟨⟨exit,t⟩,hit,rest⟩ := unpack ok
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    exact ⟨exit,t,hit,guarded yes,rfl⟩
  · rintro ⟨exit,t,hit,yes,rfl⟩
    have good : (guard (IteratorTrace.found t (some name) exit) : Option Unit) = some () := by
      rw [yes];rfl
    exact repack hit (repack good rfl)

theorem thrown {s z name} (ok : Raises s z name) :
    ∃ exit, IteratorTrace.Dispatched (core s.1) s.2.2 s.2.1 .next (exit,z.2.2) ∧
      ((exit = .typeError ∧ name = "TypeError") ∨
       (∃ i ctor, exit = .throwValue (.object i) ∧ IteratorPlan.initial.extra.errors.lookup name = some ctor ∧
        Get IteratorTrace.call z.2.2 i (key "constructor") (.object i) z.2.2.nodes.length
          (.normal (.object ctor),z.2.2))) := by
  obtain ⟨exit,t,hit,yes,rfl⟩ := ok
  refine ⟨exit,(asked hit).2.1,?_⟩
  cases exit with
  | typeError =>
    exact .inl ⟨rfl,Option.some.inj (of_decide_eq_true yes)⟩
  | throwValue v =>
    cases v with
    | object i =>
      obtain ⟨ctor,known,read⟩ := IteratorTrace.constructor_observed yes
      exact .inr ⟨i,ctor,rfl,known,read⟩
    | _ => cases yes
  | normal => cases yes

def run (s : State) : Command → Option State
  | .request q b => request s q b
  | .error name => error s name
  | .same x k v => do
    guard (decide (IteratorTrace.read s.2.2 x k = some (.primitive v)))
    return s

def Step (s z : State) : Command → Prop
  | .request q b => Requested s z q b
  | .error name => Raises s z name
  | .same x k v => IteratorTrace.read s.2.2 x k = some (.primitive v) ∧ s = z

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | request => exact request_iff
  | error => exact error_iff
  | same x k v =>
    constructor
    · intro ok
      obtain ⟨_,yes,eq⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded yes),Option.some.inj eq⟩
    · rintro ⟨hit,rfl⟩
      rw [run,decide_eq_true hit]
      rfl
end JsProof.Test262.IteratorNested
