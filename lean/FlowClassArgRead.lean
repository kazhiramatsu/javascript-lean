import FlowClassSlotFile
import FlowClassOrdinaryGet
import Test262ArgumentDefaultsFacts

/-! Non-simple parameters see the allocated, unmapped arguments
    object. A default initializer performs ordinary Get only on the
    undefined branch. The supported keys resolve without invoking user code. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults.DefaultMapFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Focus Code Move frame focus chain step step_iff)

abbrev Dispatcher := Flow.OrdinaryAccess.Dispatcher DescriptorScripts.State Empty Empty

def missing : Dispatcher := fun _ _ _ => .done .typeError
def unavailable : Calls DescriptorScripts.State := fun _ _ _ h => (.typeError,h)

theorem no_getter : Flow.OrdinaryAccess.Dispatches machine missing unavailable := by
  intro id receiver args h result t
  rw [Flow.Linear.runs_iff]
  rfl

def key (fire : Dispatcher) (i : ObjectId) (k : KeyRef) : Code Val :=
  (Flow.OrdinaryAccess.get fire i k.key (.object i) 2).bind fun
  | .normal v => .done v
  | _ => .blocked "abrupt arguments read"

theorem key_effect {fire call p m}
    (dispatch : Flow.OrdinaryAccess.Dispatches machine fire call)
    (entry : Entered p m) (k : KeyRef) (ok : k.admissible) :
    effect (key fire m.id k) m.heap = some (k.read p.values,m.heap) := by
  have read := (Flow.OrdinaryAccess.get_iff dispatch m.id k.key (.object m.id) 2).mpr
    (Objects.get_iff.mp (entry.get k ok call))
  rw [key,sequence,Flow.Linear.runs_iff.mp read]
  rfl

def resolve (i : ObjectId) (f : Formal) : Val → Code Val
  | .primitive .undef =>
    match f.init with
    | none => .done .undef
    | some (.literal v) => .done (constant v)
    | some (.argument k) => key missing i k
  | v => .done v

theorem resolve_effect {p m} (entry : Entered p m) (f : Formal) (v : Val)
    (safe : f.safe = true) :
    effect (resolve m.id f v) m.heap = some (f.resolve p.values v,m.heap) := by
  cases v with
  | primitive v =>
    cases v with
    | undef =>
      rcases f with ⟨name,init⟩
      cases init with
      | none => rfl
      | some expr =>
        cases expr with
        | literal => rfl
        | argument k =>
          apply key_effect no_getter entry k
          cases k with
          | size => exact True.intro
          | index n => change n < 8; exact of_decide_eq_true safe
    | _ => rfl
  | _ => rfl

def resolveAll (i : ObjectId) : List Formal → List Val → Code (List Val)
  | [],_ => .done []
  | f::fs,vs =>
    (resolve i f (vs.head?.getD .undef)).bind fun v =>
    (resolveAll i fs vs.tail).bind fun rest =>
    .done (v::rest)

theorem resolved {p m} (entry : Entered p m) (ps : List Formal) (vs : List Val)
    (safe : ps.all Formal.safe = true) :
    effect (resolveAll m.id ps vs) m.heap = some (bindAll p.values ps vs,m.heap) := by
  induction ps generalizing vs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    rw [resolveAll,sequence,resolve_effect entry _ _ safe.1]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih _ safe.2]
    rfl

end JsProof.Test262.ArgumentDefaults.DefaultMapFlow
