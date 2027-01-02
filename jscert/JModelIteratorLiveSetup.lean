import JModelIteratorLiveMethod
import JModelIteratorConsumerBoundary

/-!
Class declarations install hidden methods on the prototype before allocating the receiver. Object literals first allocate the receiver and install their methods on it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
open IteratorShape (ordinaryFunction)
open IteratorPlan (hidden)
open IteratorFrom (property)
open IteratorAdapters (defineClass define_iff prototype prototype_iff instantiate instance_iff)
open IteratorConsumerVM (allocate_iff)

def method (cls : Bool) (owner : ObjectId) (table : Table) (q : Request) (b : Body) :
    Code Memory Table :=
  .read fun h => fetch (h.node owner) fun o =>
    (FromClient.allocate ordinaryFunction).bind fun f =>
      let d := if cls then hidden f else Descriptor.fresh (.object f)
      .read fun u => .write (u.setNode owner (o.put (property q) d)) (.done ((f,b)::table))

theorem method_iff {cls : Bool} {table : Table} :
    Ends (method cls i table q b) h fs t ↔
      IteratorLive.method cls h i table q b = some (t,fs) := by
  rw [relation,Flow.Linear.runs_iff,method,effect,Flow.Linear.lookup,IteratorLive.method]
  cases h.node i with
  | none => constructor <;> intro bad <;> cases bad
  | some obj => constructor <;> intro eq <;> cases eq <;> rfl

def methods (a : Definition) (i : ObjectId) : Code Memory Table :=
  (method a.isClass i [] .next a.next).bind fun table =>
    match a.leave with
    | none => .done table
    | some body => method a.isClass i table .leave body

theorem methods_iff :
    Ends (methods a i) h fs t ↔ IteratorLive.methods a h i = some (t,fs) := by
  rw [methods,AsyncMachine.bind,IteratorLive.methods]
  constructor
  · rintro ⟨table,u,first,last⟩
    rw [method_iff.mp first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases opt : a.leave with
    | none =>
      rw [opt] at last
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp last)
      rfl
    | some body => rw [opt] at last; exact method_iff.mp last
  · intro ok
    obtain ⟨⟨u,table⟩,first,last⟩ := Assign.bind_some_iff.mp ok
    refine ⟨table,u,method_iff.mpr first,?_⟩
    cases opt : a.leave with
    | none => rw [opt] at last; cases last; exact relation.mpr .done
    | some body => rw [opt] at last; exact method_iff.mpr last

def Start (a : Definition) (s : Setup) :=
  if a.isClass then
    ∃ c h proto t, Ends (defineClass false) initial c h ∧ Ends (prototype c) h proto h ∧
      Ends (methods a proto) h s.table t ∧ Ends (instantiate c false) t s.receiver s.heap
  else ∃ h, Ends (FromClient.allocate {prototype := some root}) initial s.receiver h ∧
    Ends (methods a s.receiver) h s.table s.heap

theorem start_iff : Start a st ↔ IteratorLive.setup a = some st := by
  obtain ⟨t,i,table⟩ := st
  rw [Start,IteratorLive.setup]
  cases a.isClass with
  | false =>
    rw [ite_eq_right (by decide : ¬false = true),ite_eq_right (by decide : ¬false = true)]
    constructor
    · rintro ⟨h,init,made⟩
      rw [allocate_iff.mp init]
      dsimp only
      rw [methods_iff.mp made]
      rfl
    · intro ok
      obtain ⟨⟨u,fs⟩,made,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact ⟨_,allocate_iff.mpr rfl,methods_iff.mpr made⟩
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    constructor
    · rintro ⟨c,h,proto,u,base,read,made,inst⟩
      exact Assign.bind_some_iff.mpr ⟨(c,h),define_iff.mp base,Assign.bind_some_iff.mpr
        ⟨proto,prototype_iff.mp read,Assign.bind_some_iff.mpr ⟨(u,table),methods_iff.mp made,
          Assign.bind_some_iff.mpr ⟨(i,t),instance_iff.mp inst,rfl⟩⟩⟩⟩
    · intro ok
      obtain ⟨⟨c,h⟩,base,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨proto,read,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨u,fs⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨j,w⟩,inst,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact ⟨c,h,proto,u,define_iff.mpr base,prototype_iff.mpr read,methods_iff.mpr made,
        instance_iff.mpr inst⟩

end JsProof.JSCert.Registered.IteratorReplacement
