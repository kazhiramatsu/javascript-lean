import Test262PrimitiveConstructGate

/-! Argument-list evaluation precedes the constructor call. An
object literal allocates the holder and its concise method without
executing the body. A nested BigInt call can already be abrupt. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveConstruct
open Objects PrimitiveHome
open Values (Datum)
open BigIntWidth (Fault Output)

inductive Argument where
  | omitted
  | literal (value : Datum)
  | nested (value : Datum)
  | hook (method : BigIntMethod.Method) (raises : Bool)
  deriving Repr, Lean.ToExpr

abbrev Prepared := Output (List Objects.Value) × Heap Unit

def functionObject : Object := {prototype := some (address .current .functionProto)}
def object : Object := {prototype := some (address .current .objectProto)}

def objectWith (method : BigIntMethod.Method) (fn : ObjectId) :=
  object.put (key method.key) (.data (.object fn) true true true)

def literalHeap (m : BigIntMethod.Method) (h : Heap Unit) : Prepared :=
  let (holder,allocated) := h.allocate object
  let (fn,called) := allocated.allocate functionObject
  (.ok [.object holder],called.setNode holder (objectWith m fn))

theorem literal_ready (m : BigIntMethod.Method) (h : Heap Unit) :
    ∃ id fn next, literalHeap m h = (.ok [.object id],next) ∧
      h.node id = none ∧ next.node id = some (objectWith m fn) ∧
      next.node fn = some functionObject ∧
      (∀ call : Calls Unit, Get call next id (key m.key) (.object id) 1
        (.normal (.object fn),next)) := by
  let first := h.allocate object
  let second := first.2.allocate functionObject
  have packet : first.2.node first.1 = some object := h.node_allocate object
  have present : second.2.node first.1 = some object :=
    Heap.allocate_preserves packet functionObject
  have distinctIds : second.1 ≠ first.1 := by
    intro eq
    have empty : first.2.node second.1 = none := first.2.allocate_fresh functionObject
    rw [eq,packet] at empty;cases empty
  have saved := Heap.node_setNode present (objectWith m second.1)
  refine ⟨first.1,second.1,second.2.setNode first.1 (objectWith m second.1),rfl,h.allocate_fresh object,saved,?_,?_⟩
  · rw [Heap.node_setNode_other _ distinctIds]
    exact first.2.node_allocate functionObject
  · intro call
    exact ⟨_,.own saved (object.own_put _ _),.data⟩

def ofResult (h : Heap Unit) (r : BigIntConversion.Result) : Prepared :=
  match r with
  | .value z => (.ok [.primitive (.big z)],h)
  | .typeError => (.error .typeError,h)
  | .syntaxError => (.error .syntaxError,h)
  | .rangeError => (.error .rangeError,h)
  | .testError => (.error .harness,h)

def prepare (h : Heap Unit) : Argument → Option Prepared
  | .omitted => some (.ok [],h)
  | .literal d => some (.ok [.primitive d],h)
  | .nested d => (BigIntConversion.invoke (.primitive d)).map (ofResult h)
  | .hook m _ => some (literalHeap m h)

inductive Evaluated (h : Heap Unit) : Argument → Prepared → Prop where
  | omitted : Evaluated h .omitted (.ok [],h)
  | literal : Evaluated h (.literal d) (.ok [.primitive d],h)
  | nested : BigIntConversion.Called (.primitive d) r → Evaluated h (.nested d) (ofResult h r)
  | hook : Evaluated h (.hook m body) (literalHeap m h)

theorem prepare_iff : prepare h x = some out ↔ Evaluated h x out := by
  constructor
  · intro ok
    cases x with
    | omitted => cases ok; exact .omitted
    | literal => cases ok; exact .literal
    | hook => cases ok; exact .hook
    | nested d =>
      rw [prepare] at ok
      cases call : BigIntConversion.invoke (.primitive d) with
      | none => rw [call] at ok;cases ok
      | some r =>
        rw [call] at ok;cases ok;exact .nested (BigIntConversion.called_iff.mp call)
  · intro derived
    cases derived with
    | nested call => rw [prepare,BigIntConversion.called_iff.mpr call];rfl
    | _ => rfl

end JsProof.Test262.PrimitiveConstruct
