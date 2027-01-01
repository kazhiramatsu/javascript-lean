import FlowKeyedRecordRoute
import FlowClassTagDisplay
import FlowClassLineage

/-!
Run prototype and tag observations in the heap of the method
itself. A successful read publishes the heap supplied by the
ordinary internal method or tag getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


def reader : Flow.OrdinaryTag.Reader ObjectBox.State Empty Empty :=
  fun i k v => .read fun h =>
    Flow.OrdinaryAccess.get (fun _ _ _ => .done (.throwValue .undef)) i k v h.nodes.length

theorem reads : Flow.OrdinaryTag.Reads machine tagOps reader := by
  have d : Flow.OrdinaryAccess.Dispatches machine
      (fun _ _ _ => .done (.throwValue .undef)) plain.calls :=
    fun _ _ _ => Flow.Effect.Implements.done _
  intro i k v h out t
  rw [reader,Flow.Runs.read_iff]
  exact Flow.OrdinaryAccess.get_iff d i k v h.nodes.length

def inspect (op : KeyedRecord.Operation) : Inspection → Plan Unit
  | .aliasType expected => .read fun s =>
    fetch (aliasRead s op) fun _ =>
      insist (callable s.heap (method op)) <|
      insist (decide (expected = GeneratorMeta.ascii "function")) (.done ())
  | .extensible expected => .read fun s =>
    fetch (locate s op) fun _ =>
    fetch (s.heap.node (method op)) fun o =>
      insist (decide (o.extensible = expected)) (.done ())
  | .tag expected => .read fun s =>
    fetch (locate s op) fun _ =>
    (isolate s.heap (Flow.OrdinaryTag.showTag tagOps reader (.object (method op)))).bind fun
      | (.normal v,t) =>
        insist (decide (v = .primitive (.text expected))) <| .write (s.update t) (.done ())
      | _ => .blocked "tag observation failed"
  | .parent => .read fun s =>
    fetch (locate s op) fun _ =>
    (isolate s.heap (Flow.PrototypeGraph.objectGet ObjectBox.realm (.object (method op)))).bind fun
      | (.normal v,t) =>
        fetch (KeyedTable.verifyRead t ObjectBox.Brand.function.ctor (key "prototype") v)
          fun _ => .write (s.update t) (.done ())
      | _ => .blocked "prototype query failed"

theorem inspect_eq (op : KeyedRecord.Operation) (k : Inspection) (s : KeyedRecord.State) :
    store (inspect op k) s = KeyedRecord.inspect s op k := by
  cases k with
  | aliasType expected =>
    rw [inspect,store_read,store_fetch,KeyedRecord.inspect]
    apply continue_eq
    intro _
    rw [store_test]
    apply continue_eq
    intro _
    rw [store_test];rfl
  | extensible expected =>
    rw [inspect,store_read,store_fetch,KeyedRecord.inspect]
    apply continue_eq
    intro _
    rw [store_fetch]
    apply continue_eq;intro _
    rw [store_test];rfl
  | tag expected =>
    rw [inspect,store_read,store_fetch,KeyedRecord.inspect]
    apply continue_eq;intro _
    rw [store_bind,isolate_eq,Flow.OrdinaryTag.show_effect reads]
    cases Tagging.run tagOps s.heap (.object (method op)) with
    | none => rfl
    | some pair =>
      obtain ⟨out,t⟩ := pair
      cases out with
      | normal v =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [store_test];rfl
      | _ => rfl
  | parent =>
    rw [inspect,store_read,store_fetch,KeyedRecord.inspect]
    apply continue_eq;intro _
    rw [store_bind,isolate_eq,Flow.PrototypeGraph.object_effect]
    cases Lineage.objectGet ObjectBox.realm s.heap (.object (method op)) with
    | none => rfl
    | some pair =>
      obtain ⟨out,t⟩ := pair
      cases out with
      | normal v =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        rw [store_fetch];rfl
      | _ => rfl

theorem inspected {item : Inspection} :
    Trace (inspect op item) s () t ↔ Inspected s op t item := by
  rw [Trace,store_trace,inspect_eq,inspect_iff]

end JsProof.Test262.KeyedRecordComposition
