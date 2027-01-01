import FlowClassTrapFrameEdit

/-! Each trap statement contributes its own effects and zero or one
    observation. A prefix can change locals or the caller's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def silent (op : Body Unit) : Body (List Event) :=
  op.bind fun _ => .done []

theorem silent_effect {op : Body Unit} {s : Frame} {out : Option Frame}
    (ok : effect op s = out.map receipt) :
    effect (silent op) s = (do return ([],← out)) := by
  rw [silent,sequence,ok]
  cases out <;> rfl

def inner : Inner → Body (List Event)
  | .assign x v => silent (outer x v)
  | .bind x v => silent (localWrite x v)
  | .reparent x y => silent (parent x y)
  | .check a => .read fun f => (verify f a).bind fun e => .done [e]

theorem inner_effect (c f) : effect (inner c) f = instruction f c := by
  cases c with
  | assign => exact silent_effect (outer_effect ..)
  | bind => exact silent_effect (local_effect ..)
  | reparent => exact silent_effect (parent_effect ..)
  | check a =>
    rw [inner,effect,instruction]
    apply (verify_read f f a).then_do
    intro e
    rfl

def body (xs : List Inner) : Body (List Event) := Flow.Batches.compile inner xs

theorem body_effect (xs f) : effect (body xs) f = perform f xs :=
  Flow.Linear.Journal.exact_run (walk := perform) inner_effect (fun _ => rfl)
    (by
      intro s c cs
      rw [perform]
      cases instruction s c with
      | none => rfl
      | some p => dsimp only [Option.bind_eq_bind,Option.bind_some]; cases perform p.2 cs <;> rfl) xs f

theorem body_trace {xs f es g} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (body xs) f)
      (Flow.VM.start (.done es) g) ↔ Performed f xs (es,g) := by
  rw [Flow.Linear.trace_iff,body_effect,perform_iff]

end JsProof.Test262.ProxyCall.TrapFlow
