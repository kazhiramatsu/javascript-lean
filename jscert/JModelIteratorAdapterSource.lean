import JModelIteratorAdapterClass
import JModelIteratorInputsStart

/-!
Construct the receiver, optional identity method and counter from the supplied class. The array comparator is allocated in the preceding result heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorAdapt (ClassSpec Source Bad Contrast Test)
open IteratorPlan (iterProto iterCtor hidden)
open IteratorShape (fromId ordinaryFunction functionProto)
open IteratorStream (iteratorKey listProto)
open Iteration.From (Handle)
open IteratorFrom (initial cfg)
open IteratorObserved (Field)
variable {fixed yes derived : Bool} {spec : ClassSpec} {src : Source} {mark : Test}
  {j c : ObjectId} {v : V} {w : Handle} {exit : Objects.Completion Handle} {q : Contrast}
def callbacks (i : ObjectId) : Option ObjectId → IteratorFrom.Env
  | some fn => IteratorFrom.one fn (.answer (.object i))
  | none => {}

def counter (i : ObjectId) (enable : Bool) : Code Memory Unit :=
  if enable then .read fun h => fetch (h.node i) fun o =>
    .write (h.setNode i (o.put (key "value") (.fresh (.primitive (.number (.ofNat 0)))))) (.done ())
  else .done ()

def ready (h : Memory) (i : ObjectId) (sym : Option ObjectId) (enable : Bool) : Option Source := do
  if enable then
    let obj ← h.node i
    let complete := obj.put (key "value") (.fresh (.primitive (.number (.ofNat 0))))
    return ⟨h.setNode i complete,i,callbacks i sym⟩
  return ⟨h,i,callbacks i sym⟩

theorem ready_iff {sym : Option ObjectId} {enable : Bool} :
    (Ends (counter i enable) h () src.heap ∧ src.receiver = i ∧ src.env = callbacks i sym) ↔
      ready h i sym enable = some src := by
  rw [relation,Flow.Linear.runs_iff]
  obtain ⟨t,j,env⟩ := src
  dsimp only
  cases enable with
  | false =>
    constructor
    · rintro ⟨hit,rfl,rfl⟩
      cases hit
      rfl
    · intro eq; cases eq; exact ⟨rfl,rfl,rfl⟩
  | true =>
    rw [counter,ready]
    rw [ite_eq_left rfl,ite_eq_left rfl,effect,Flow.Linear.lookup]
    cases h.node i with
    | none =>
      constructor
      · rintro ⟨bad,_⟩; cases bad
      · intro bad; cases bad
    | some o =>
      constructor
      · rintro ⟨hit,rfl,rfl⟩
        cases hit
        rfl
      · intro eq; cases eq; exact ⟨rfl,rfl,rfl⟩

def Construct (spec : ClassSpec) (s : Source) :=
  ∃ c t p proto w sym i h, Ends (defineClass spec.derived) initial c t ∧
    Ends (prototype c) t p t ∧ t.node p = some proto ∧ Ends (install p proto spec.identity) t sym w ∧
    Ends (instantiate c spec.derived) w i h ∧ Ends (counter i spec.counter) h () s.heap ∧
    s.receiver = i ∧ s.env = callbacks i sym

theorem construct_iff : Construct spec src ↔ IteratorAdapt.source spec = some src := by
  constructor
  · rintro ⟨c,t,p,proto,w,sym,i,h,made,parent,got,set,built,finish⟩
    rw [IteratorAdapt.source,define_iff.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [prototype_iff.mp parent]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [got]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [install_iff.mp set]
    dsimp only
    rw [instance_iff.mp built]
    have last := (ready_iff (sym:=sym)).mp finish
    cases sym <;> exact last
  · intro ok
    obtain ⟨⟨c,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,parent,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨proto,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases step : IteratorAdapt.install t p proto spec.identity with
    | mk w sym =>
      rw [step] at rest
      obtain ⟨⟨i,h⟩,built,last⟩ := Assign.bind_some_iff.mp rest
      refine ⟨c,t,p,proto,w,sym,i,h,define_iff.mpr made,prototype_iff.mpr parent,got,
        install_iff.mpr step,instance_iff.mpr built,ready_iff.mpr ?_⟩
      cases sym <;> exact last

def ArrayInput (h : Memory) (items : List Nat) (s : Source) :=
  Ends (IteratorInputVM.create listProto (items.map fun n => .number (.ofNat n)))
    h (.object s.receiver) s.heap ∧ s.env = {}

theorem array_iff {items : List Nat} :
    ArrayInput h items src ↔ IteratorAdapt.arraySource h items = some src := by
  obtain ⟨t,j,env⟩ := src
  rw [ArrayInput,relation,Flow.Linear.runs_iff,IteratorInputVM.create_eq,Option.some.injEq]
  constructor
  · rintro ⟨got,rfl⟩
    cases got
    rfl
  · intro ok
    cases ok
    exact ⟨rfl,rfl⟩

end JsProof.JSCert.Registered.IteratorAdapters
