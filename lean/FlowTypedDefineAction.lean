import FlowTypedDefineProperty
import FlowLinearOptional

/-! Execute one descriptor-test operation, preserving any captured
descriptor across calls and mutating probes. A capture stores the full
descriptor so subsequent checks inspect precisely that snapshot. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineComposition
open TypedDefine
open Objects (Heap ObjectId Object Key)
open GeneratorMeta (V flag key num)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code effect store fetch require insist machine)
open DataViewFlow (Trace)
variable {p : TypedDefine.Program} {a : EnvironmentView} {h t : Frame}
  {family : Family} {s : Style} {q : Key} {e : Element} {f : Factory}

def perform (a : EnvironmentView) (h : Frame) (o : Object) : Action → Code Frame Unit
  | .functions _ | .symbol _ => .done ()
  | .put n =>
    (contents.embed (write (Name.ref a.dynamic n))).bind fun
      | .normal true => .done ()
      | _ => .blocked "assignment failed"
  | .close =>
    insist a.style.onlyFixed <|
      .write {h with heap:=h.heap.setNode 1 (Objects.Integrity.close o)} (.done ())
  | .define n attr ok =>
    (contents.embed (reflect (Name.ref a.dynamic n) attr a.big)).bind fun
      | .normal (.primitive (.flag b)) => require (b = ok) (.done ())
      | _ => .blocked "unexpected Reflect.defineProperty completion"
  | .check n op => contents.embed (probe (Name.ref a.dynamic n) op)
  | .value n =>
    (contents.embed (read (Name.ref a.dynamic n))).bind fun
      | .normal v => require (v = fortyTwo (a.style.loop && a.big)) (.done ())
      | _ => .blocked "property read failed"
  | .absent n _ => insist (o.own (Name.ref a.dynamic n)).isNone (.done ())
  | .descriptor n => fetch (o.own (Name.ref a.dynamic n)) fun d =>
      .write {h with desc:=some d} (.done ())
  | .pair =>
    match h.desc with
    | some (.accessor (some 2) (some 3) _ _) => .done ()
    | _ => .blocked "unexpected accessor pair"
  | .enumerable => insist (h.desc.any Objects.Descriptor.enumerable) (.done ())
  | .firstMissing => insist (a.style.loop && (o.own (Objects.Assign.indexKey 0)).isNone) (.done ())
  | .emptyLength => insist a.style.loop (.done ())

def action (a : EnvironmentView) (op : Action) : Code Frame Unit :=
  .read fun h => fetch (h.heap.node 1) fun o => perform a h o op

theorem write_store (k : Key) (h : Frame) :
    store ((contents.embed (write k)).bind fun
      | .normal true => .done ()
      | _ => .blocked "assignment failed") h =
      (do let (.normal true,u) ← Objects.set DescriptorScripts.invoke h.heap 1 k (flag true)
            receiver 3 | none
          return {h with heap:=u}) := by
  rw [Flow.Linear.store_bind,contents.embedded,write_effect]
  dsimp only [contents]
  cases Objects.set DescriptorScripts.invoke h.heap 1 k (flag true) receiver 3 with
  | none => rfl
  | some pair =>
    obtain ⟨status,t⟩ := pair
    cases status with
    | normal v => cases v <;> rfl
    | _ => rfl

theorem probe_store (k : Key) (op : DescriptorScripts.Probe) (h : Frame) :
    store (contents.embed (probe k op)) h =
      (do let u ← DescriptorScripts.inspectProbe op h.heap receiver (EnvValue k) .undef none
          return {h with heap:=u}) := by
  rw [store,contents.embedded,probe_effect]
  dsimp only [contents]
  cases DescriptorScripts.inspectProbe op h.heap receiver (EnvValue k) .undef none <;> rfl

end JsProof.Test262.TypedDefineComposition
