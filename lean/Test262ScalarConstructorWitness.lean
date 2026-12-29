import Test262ScalarConstructorRealm

/-!
The descriptor helpers inspect a fresh materialized object. A rejected write preserves the saved binding. A non-strict deletion returns false and the later strict deletion throws. Neither a shadowed method nor a getter is supplied by the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarConstructor
open JsProof.Values JsProof.Objects
open PrototypeGlobals (key parent root global ctor functionPrototype objectPrototype)
open IntrinsicOwn (Reads Present)
open PrototypeGuards (Fixed Refuses)

def bool (b : Bool) := Objects.Value.primitive (.flag b)
def trial := Objects.Value.primitive (.number (.ofNat 1))
def name := key "x"

def binding (v : Objects.Value) :=
  fresh.setNode global (env.put name (.data v true true false))

def declared := binding (.primitive .undef)
def saved := binding protoValue

structure Binding : Prop where
  hoisted : Reads declared global name (.primitive .undef)
  resolved : Reads declared global (key "Boolean") (.object boolId)
  before : Reads declared boolId prototypeKey protoValue
  update : ∀ call, Objects.Set call declared global name protoValue (.object global) 1
    (.normal true,saved)
  unchanged : saved.node boolId = some boolNode
  read : Reads saved global name protoValue

theorem assigned : Binding := by
  refine ⟨?_,?_,?_,?_,rfl,?_⟩ <;> intro c
  all_goals first | exact get_iff.mpr rfl | exact set_iff.mpr rfl

structure Snapshot (h t : Heap Unit) (j : ObjectId) : Prop where
  lookup : IntrinsicOwn.getOwnDescriptor h boolId root prototypeKey = some (.normal (.object j),t)
  freshId : IntrinsicOwn.Fresh h t root j descriptor
  writable : Reads t j IntrinsicOwn.Part.writable.key (bool false)
  configurable : Reads t j IntrinsicOwn.Part.configurable.key (bool false)
  enumerable : Reads t j IntrinsicOwn.Part.enumerable.key (bool false)
  value : Reads t j IntrinsicOwn.Part.value.key protoValue
  fixed : Fixed t boolId prototypeKey protoValue

theorem inspect {h : Heap Unit} (has : h.node boolId = some boolNode) : ∃ t j, Snapshot h t j := by
  obtain ⟨j,t,eq,new⟩ := IntrinsicOwn.returned has present.2 root
  exact ⟨t,j,eq,new,new.read (f:=.writable) rfl,new.read (f:=.configurable) rfl,
    new.read (f:=.enumerable) rfl,new.read (f:=.value) rfl,_,new.preserves has,present.2⟩

structure WriteEffect (t : Heap Unit) (j : ObjectId) : Prop where
  before : Binding
  checked : Snapshot saved t j
  probe : ∀ call, Properties.WriteProbe call t boolId prototypeKey protoValue trial false t
  sameValue : Reads t boolId prototypeKey protoValue ∧ Reads t global name protoValue ∧
    Properties.same protoValue protoValue = true

theorem write : ∃ t j, WriteEffect t j := by
  obtain ⟨t,j,seen⟩ := inspect assigned.unchanged
  refine ⟨t,j,assigned,seen,fun call => PrototypeGuards.read_only seen.fixed call _ ?_,
    IntrinsicOwn.reads (seen.freshId.preserves assigned.unchanged) present.2,?_,(Properties.same_iff _ _).mpr rfl⟩
  · intro eq
    cases eq
  · exact IntrinsicOwn.reads (seen.freshId.preserves (i:=global)
      (o:=env.put name (.data protoValue true true false)) rfl) (Object.own_put _ _ _)

structure DeleteEffect (t : Heap Unit) (j : ObjectId) : Prop where
  checked : Snapshot fresh t j
  status : Refuses t boolId prototypeKey
  retained : Present t boolId prototypeKey true
  strictError : (Deletion.remove t boolId prototypeKey).map (Deletion.enforce true) =
    some (.typeError,t)

theorem deletion : ∃ t j, DeleteEffect t j := by
  obtain ⟨t,j,seen⟩ := inspect present.1
  have status := PrototypeGuards.refuses seen.fixed
  exact ⟨t,j,seen,status,⟨_,seen.freshId.preserves present.1,rfl⟩,status.2.2⟩

def inherited (receiver : ObjectId) (method : String) (id : ObjectId) :=
  ∀ call, Get call fresh receiver (key method) (.object receiver) 3 (.normal (.object id),fresh)

def own (receiver : ObjectId) (k : Key) : Option Descriptor := do
  let obj ← fresh.node receiver
  obj.own k

def propertyIsEnumerable (receiver : ObjectId) (k : Key) :=
  (own receiver k).any Descriptor.enumerable

structure Hidden : Prop where
  method : inherited boolId "propertyIsEnumerable" (PrototypeGlobals.firstMethod + 5)
  ownResult : propertyIsEnumerable boolId prototypeKey = false
  notVisible : ¬ Properties.Enumerates fresh boolId prototypeKey
  quiet : ForIn.Silent fresh (some boolId)
  unbound : Present fresh global name false

theorem hidden : Hidden :=
  ⟨fun _ => get_iff.mpr rfl,rfl,PrototypeGuards.hidden fixed,quiet,_,builtin_links.1,rfl⟩

structure Missing : Prop where
  method : inherited bigintId "hasOwnProperty" (PrototypeGlobals.firstMethod + 3)
  absent : Present fresh bigintId (key "parseInt") false
  test : (own bigintId (key "parseInt")).isSome = false
  positive : Present fresh bigintId (key "asIntN") true ∧
    Present fresh bigintId (key "asUintN") true

theorem missing : Missing :=
  ⟨fun _ => get_iff.mpr rfl,⟨bigintNode,rfl,rfl⟩,rfl,⟨bigintNode,rfl,rfl⟩,bigintNode,rfl,rfl⟩

end JsProof.Test262.ScalarConstructor
