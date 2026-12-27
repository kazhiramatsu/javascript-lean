import Test262DataViewDirect

/-! A direct intrinsic construction and the separate Reflect.construct
probe in the pinned isConstructor.js helper. The probe uses an ordinary
target with an empty body. It does not invoke the DataView constructor. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewHelpers
open Objects DataViews Construction
open DataViewDirect (Operands)

structure Setup where
  shared : Bool
  bytes : Nat
  offset : Option Nat
  deriving Repr, Lean.ToExpr

def Setup.request (s : Setup) : DataViewDirect.Request :=
  ⟨true,.buffer s.shared s.bytes,
    s.offset.map (fun n => .arg (.literal (.constant (.whole false n)))),none⟩

structure Result where
  args : Operands
  value : Construction.View
  after : DataViewRange.State

def make (s : Setup) : Option Result := do
  let args ← s.request.resolve DataViewDirect.initial
  let (.ok v,t) := args.execute true | none
  return ⟨args,v,t⟩

def Created (s : Setup) (r : Result) : Prop :=
  s.request.resolve DataViewDirect.initial = some r.args ∧
  DataViewDirect.Succeeded r.args true r.value r.after

theorem created_iff : make s = some r ↔ Created s r := by
  rw [make]
  constructor
  · intro ok
    obtain ⟨args,found,done⟩ := Assign.bind_some_iff.mp ok
    cases outcome : args.execute true with
    | mk result after =>
      rw [outcome] at done
      cases result with
      | error e => cases done
      | ok v => cases done;exact ⟨found,constructs_iff.mp outcome⟩
  · rintro ⟨found,run⟩
    rw [found]
    dsimp only [Bind.bind,Option.bind,Operands.execute]
    rw [constructs_iff.mpr run];rfl

theorem Created.backing (ok : Created s r) :
    let h := DataViewDirect.commit r.after r.value
    DataViews.get (DataViewTable.slots h.heap) h.observe (.object r.value.created.object) .buffer =
      .ok r.args.object ∧ r.value.created.prototype = DataViewDirect.prototype :=
  ⟨ok.2.buffer_identity,ok.2.identity.2⟩

def prototypeKey := Key.string (Assignments.ascii "prototype")

-- Project only the receiver of the prototype Get. The value refers to
-- DataView.prototype under the script Store's stable identity scheme.
def target : Object := DataViewDirect.functionObject.put prototypeKey
  (.data (.object DataViewDirect.prototype) false false false)

def probeHeap : Heap Unit := ⟨[target],()⟩

def constructorTest :=
  let store := DataViewDirect.initialStore
  let ctor := Objects.Value.object DataViewDirect.constructor
  store.callable ctor && store.constructible ctor

structure Probed : Prop where
  function : DataViewDirect.initialStore.callable (.object DataViewDirect.constructor) = true
  targetOK : Constructors.Constructible .ordinary
  newTarget : DataViewDirect.initialStore.constructible (.object DataViewDirect.constructor) = true
  read : ∀ call : Calls Unit,
    Get call probeHeap 0 prototypeKey (.object 0) 1
      (.normal (.object DataViewDirect.prototype),probeHeap)
  allocated : ∀ (h : Heap Unit),
    let created := h.allocate DataViewDirect.viewObject
    h.node created.1 = none ∧ created.2.node created.1 = some DataViewDirect.viewObject

theorem probed : Probed :=
  ⟨rfl,.ordinary,rfl,fun _ => get_iff.mpr rfl,fun h =>
    ⟨h.allocate_fresh DataViewDirect.viewObject,h.node_allocate _⟩⟩

theorem constructor_test : constructorTest = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨probed.function,probed.newTarget⟩

def query (expected : Bool) (s : Setup) :=
  decide (constructorTest = expected) && (make s).isSome

theorem query_iff :
    query expected s = true ↔ Probed ∧ expected = true ∧ ∃ r, Created s r := by
  rw [query,Bool.and_eq_true,decide_eq_true_eq,constructor_test]
  constructor
  · rintro ⟨rfl,ok⟩
    cases made : make s with
    | none => rw [made] at ok;cases ok
    | some r => exact ⟨probed,rfl,r,created_iff.mp made⟩
  · rintro ⟨_,rfl,r,ok⟩
    rw [created_iff.mpr ok];exact ⟨rfl,rfl⟩

end JsProof.Test262.DataViewHelpers
