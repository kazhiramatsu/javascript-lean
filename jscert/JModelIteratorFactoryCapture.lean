import JModelIteratorFactoryBind
import FlowLinearFetch

/-!
Record the two inherited accesses both before and after receiver creation. A shorthand receiver gets a separate node carrying the unforced next value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFactories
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
open IteratorInputs (Atom hooks context)
open IteratorPlan (Apply iterProto)
open Test262.IteratorBinding (Bound bindId bindKey)
open IteratorApply (dispatch dispatch_iff)
open IteratorDense (value value_iff)
variable {a : Apply} {s u z : IteratorApply.Env} {v : V} {b : Bound}
  {short wanted exactSlot : Bool} {x y : Atom} {ex : Option Bool}
open Test262.IteratorBinding (Captured bindTo BoundTo receiver)
open GeneratorMeta (guarded)

def Capture (fixed : Bool) (h : Memory) (m : Method) (self arg : V) (b : Bound) :=
  Pair fixed h m ∧ Metadata h m b ∧ b.binding = ⟨m.id,self,[arg]⟩

theorem captured :
    Capture false h m self arg b ↔ Captured h m self arg b := by
  constructor
  · rintro ⟨⟨first,second⟩,made,tag⟩
    exact ⟨found.mp first,IteratorApply.read_iff.mp second,metadata_bound.mp made,fresh made,tag⟩
  · rintro ⟨first,second,made,_,tag⟩
    exact ⟨⟨found.mpr first,IteratorApply.read_iff.mpr second⟩,metadata_bound.mpr made,tag⟩

theorem capture_iff :
    Capture true h m self arg b ↔ Test262.IteratorBinding.bind h m self arg = some b := by
  constructor
  · rintro ⟨⟨first,second⟩,made,tag⟩
    rw [Test262.IteratorBinding.bind,resolve.mp first,bind_slot_iff.mp second,
      metadata_iff.mp made]
    cases b
    cases tag
    rfl
  · intro ran
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨c,t⟩,made,eq⟩ := Assign.bind_some_iff.mp rest
    cases c with
    | normal i =>
      cases eq
      exact ⟨⟨resolve.mpr (guarded first),bind_slot_iff.mpr
        (of_decide_eq_true (guarded second))⟩,metadata_iff.mpr made,rfl⟩
    | _ => cases eq

def owner (v : V) (short : Bool) : Code Memory V :=
  if short then
    (FromClient.allocate {prototype := some root, properties := [(Keyed.Constructor.nextKey,.fresh v)]}).bind fun j => .done (.object j)
  else .done v

theorem owner_iff :
    Ends (owner v short) h self t ↔ receiver h v short = (self,t) := by
  rw [relation,Flow.Linear.runs_iff]
  cases short <;> exact Option.some.injEq _ _ |>.to_iff

def load (a : Apply) : Code Memory V :=
  fetch (IteratorLazy.argument a.arg) .done

theorem load_iff : Ends (load a) h arg h ↔ IteratorLazy.argument a.arg = some arg := by
  rw [load,relation,Flow.Linear.fetch_done,and_iff_left rfl]

def Wrap (fixed : Bool) (h : Memory) (a : Apply) (v : V) (short : Bool) (b : Bound) :=
  Pair fixed h a.method ∧ ∃ self t arg, Ends (owner v short) h self t ∧
    Ends (load a) t arg t ∧ Capture fixed t a.method self arg b

theorem weaken (made : Wrap true h a v short b) : Wrap false h a v short b := by
  obtain ⟨first,self,t,arg,owner,got,second,rest⟩ := made
  exact ⟨relax first,self,t,arg,owner,got,relax second,rest⟩

theorem wrap_iff :
    Wrap false h a v short b ↔ BoundTo h a v short b := by
  constructor
  · rintro ⟨⟨first,second⟩,self,t,arg,made,got,cap⟩
    refine ⟨found.mp first,IteratorApply.read_iff.mp second,arg,load_iff.mp got,?_⟩
    rw [owner_iff.mp made]
    exact captured.mp cap
  · rintro ⟨first,second,arg,got,cap⟩
    exact ⟨⟨found.mpr first,IteratorApply.read_iff.mpr second⟩,_,_,arg,
      owner_iff.mpr rfl,load_iff.mpr got,captured.mpr cap⟩

theorem bind_to_iff :
    Wrap true h a v short b ↔ bindTo h a v short = some b := by
  constructor
  · rintro ⟨⟨first,second⟩,self,t,arg,made,got,cap⟩
    rw [bindTo,resolve.mp first,bind_slot_iff.mp second,owner_iff.mp made,load_iff.mp got]
    exact capture_iff.mp cap
  · intro ran
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨arg,got,cap⟩ := Assign.bind_some_iff.mp rest
    exact ⟨⟨resolve.mpr (guarded first),bind_slot_iff.mpr
      (of_decide_eq_true (guarded second))⟩,_,_,arg,owner_iff.mpr rfl,
      load_iff.mpr got,capture_iff.mpr cap⟩

end JsProof.JSCert.Registered.IteratorFactories
