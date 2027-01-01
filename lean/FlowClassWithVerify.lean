import FlowClassWithEdits
import FlowGeneratorMetaWrite

/-! Use the existing write, readback, conditional restoration and delete
    plans. Only the resulting object heap crosses the helper boundary. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found after)
open Flow.Linear.Query (Reads)
open GeneratorMetaComposition (writer erase writer_eq erase_eq)

def scratch (h : Store) : GeneratorMeta.World := {helpers := .property, heap := h}

def trial (p : GeneratorMetaComposition.Code Unit) (h : Store) : Code Store :=
  (isolate (scratch h) p).bind fun r => .done r.2.heap

theorem trial_read {p : GeneratorMetaComposition.Code Unit} {h out} (s : World)
    (ok : effect p (scratch h) =
      out.map (GeneratorMetaComposition.replaceHeap (scratch h))) :
    Reads s (trial p h) out := by
  unfold Reads
  rw [trial,sequence,Flow.Linear.isolate_eq,ok]
  cases out <;> rfl

def descriptor (x : String) (k : Key) (d : Objects.Properties.Fields) : Code Unit :=
  .read fun s => insist (decide (s.helper = Helpers.property)) <|
  fetch (s.idOf x) fun i =>
  fetch (s.ordinary i) fun o =>
  insist (o.prototype == some 0) <|
  fetch (o.own k) fun
  | .data old w e c =>
    insist (decide (d = verify.FieldsRead old w e c)) <|
      (trial (writer i k old w) s.heap).bind fun test =>
      (trial (erase i k c) test).bind fun final =>
      .write ({s with heap := final} : World) <|
      .read fun u => .write (u.emit (.descriptor k old)) (.done ())
  | _ => .blocked "expected a data descriptor"

theorem descriptor_effect (x k d s) :
    effect (descriptor x k d) s = (verify s x k d).map receipt := by
  rw [descriptor,effect,verify]
  apply allow
  intro _
  apply found
  intro i
  apply found
  intro o
  apply allow
  intro _
  apply found
  intro desc
  cases desc with
  | accessor => rfl
  | data old w e c =>
    apply allow
    intro _
    apply after (trial_read s (writer_eq i k old w (scratch s.heap)))
    intro t
    apply after (trial_read s (erase_eq i k c (scratch t)))
    intro final
    rfl

end JsProof.Test262.ProxyWith.ScopeFlow
