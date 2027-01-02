import JModelArraySetterStatement

/-! Hoist every callback in order. Search scripts allocate their two
opaque intrinsic identities before declaration processing. This profile
allows exposing them as properties only, with no dynamic calls. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArraySetterVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence insist runs_iff effect_of_implements)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Test262.SetterScripts (V Realm Registry Machine State)
open Test262.SearchEffects.HookFlow (Code ResultCode)
variable {entries : Registry} {h t u : Realm} {i : ObjectId} {k : Key} {v : V}
open SetterScripts (Expect Scalar Intrinsic)
open CallbackScripts (Table)
open Flow.Linear.Gate (allow found)
variable {m z : SetterScripts.Machine} {fs : Table}

open SetterScripts (Statement)
open CallbackScripts (routine instantiate)

def initial (search : Bool) : Code Unit :=
  if search then
    .read fun h =>
      let (number,t) := h.allocate (routine 1)
      .write t <| .read fun next =>
        let (evaluator,u) := next.allocate (routine 1)
        .write u <| .read fun first =>
          .write (SearchEffects.bindName first Intrinsic.number.name (.object number)) <|
          .read fun second =>
            .write (SearchEffects.bindName second Intrinsic.evaluator.name (.object evaluator))
              (.done ())
  else .done ()

theorem prepared (search) :
    effect (initial search) SearchEffects.initial = some ((), SetterScripts.initial search) := by
  cases search <;> rfl

def register (fs : Table) (name : String) (cb : CallbackScripts.Callback) : Code Table :=
  insist (!(fs.any fun b => b.name == name)) <|
    .read fun h =>
      let (id,t) := h.allocate (routine cb.params.length)
      .write t <|
      .read fun u => .write (SearchEffects.bindName u name (.object id))
        (.done (⟨name,id,cb⟩::fs))

theorem register_effect (fs name cb h) :
    effect (register fs name cb) h = CallbackScripts.register fs h name cb := by
  rw [register,CallbackScripts.register]
  apply Flow.Linear.Gate.allowed
  intro _
  rfl

def declarations (fs : Table) : List CallbackScripts.Statement → Code Table
  | [] => .done fs
  | .declaration name cb :: tail => (register fs name cb).bind fun next => declarations next tail
  | _ :: tail => declarations fs tail

theorem declarations_effect (fs xs h) :
    effect (declarations fs xs) h = instantiate fs h xs := by
  induction xs generalizing h fs with
  | nil => rfl
  | cons s tail ih =>
    cases s with
    | declaration name cb =>
      rw [declarations,instantiate]
      apply receiving (register_effect fs name cb h)
      exact ih
    | _ => exact ih fs h

def hoist (ss : List Statement) : Code Table :=
  (initial (ss.any Statement.lookup)).bind fun _ =>
    declarations [] (ss.filterMap Statement.declaration)

theorem hoisted {ss} : Runs machine (hoist ss) SearchEffects.initial fs h ↔
    SetterScripts.hoist ss = some (fs,h) := by
  rw [runs_iff,hoist,sequence,prepared]
  exact congrArg (fun o => o = some (fs,h)) (declarations_effect _ _ _) |>.to_iff

end JsProof.JSCert.Registered.ArraySetterVM
