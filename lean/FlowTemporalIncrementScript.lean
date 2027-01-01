import FlowTemporalIncrementBody
import FlowTemporalIncrementSetup

/-!
The original relation does not constrain the source and date identifiers
outside spread. Normalizing just those unused identifiers preserves each
call, including its actual post-state. The VM builds its own identifiers
from operand allocation and uses the same heap as the original script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


theorem normalized_literal (given : Literal r p.layout ids.source ids.date e x w t) :
    Literal r p.layout (normalize p ids).source (normalize p ids).date e x w t := by
  unfold normalize
  cases l : p.layout with
  | spread =>
    rw [l] at given
    exact given
  | direct | smallest =>
    rw [l] at given
    exact ⟨given.fresh,given.evaluated,given.result⟩

theorem normalized_invoke (given : Invoke strict r p ids e w t) :
    Invoke strict r p (normalize p ids) e w t := by
  obtain ⟨x,u,mid,a⟩ := given
  exact ⟨x,u,mid,a.resolved,a.callable,a.property,normalized_literal a.options,
    a.enter,a.convert,a.order,a.observed,a.caught⟩

theorem normalized_body (given : Body strict r p ids w xs t) :
    Body strict r p (normalize p ids) w xs t := by
  induction given with
  | done => exact .done
  | more step ext _ ih => exact .more (normalized_invoke step) ext ih

def program (strict : Bool) (global : Object) (r : Realm)
    (p : TemporalIncrement.Program) : Code S Unit :=
  (setup r p).bind fun ids => body strict global r p ids p.arguments

theorem executed_iff (live : Live r p.site w) (clean : Clean r w) (checked : Checked p) :
    Trace (program strict global r p) w () t ↔ Executed strict r p w t := by
  rw [TemporalWorld.trace_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨ids,u,bindings,run⟩
    obtain ⟨pre,ext⟩ := initial live clean checked bindings
    exact ⟨ids,u,(setup_iff.mp bindings).1,pre,(body_iff pre).mp run,
      World.append ext (body_frame pre run).1⟩
  · rintro ⟨ids,u,bindings,pre,done,_⟩
    exact ⟨_,_,setup_run bindings,(body_iff (normalize_context pre)).mpr (normalized_body done)⟩

theorem final_unique (live : Live r p.site w) (clean : Clean r w) (checked : Checked p)
    (one : Executed strict r p w t) (two : Executed strict r p w u) : t = u :=
  (TemporalWorld.unique ((executed_iff (global:={}) live clean checked).mpr one)
    ((executed_iff live clean checked).mpr two)).2

end JsProof.Test262.TemporalIncrementComposition
