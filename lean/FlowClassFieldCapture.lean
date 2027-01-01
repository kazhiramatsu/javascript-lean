import FlowObjectEffect
import ObjectClassSchedule

/-! Evaluate all computed names in order. Conversion of the current
    key precedes evaluation of the next name. Neither conversion nor
    capture executes an initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.FieldSchedule
open Objects (Heap Key ObjectId)
open Objects.ClassDefinition (Eval Start Pending Field)
open Objects.Compound.Property (Hooks)
open ObjectEffect (Code next chain)
open Effect (Implements)

variable {S Q R A : Type} {sys : System (Heap S) Q R}

def key (hooks : Hooks S) : Objects.Value → Code S Q R Key
  | .primitive (.text text) => .done (.normal (.string text))
  | .symbol id => .done (.normal (.symbol id))
  | v => ObjectEffect.lift (fun h => hooks.toKey h v)

theorem key_iff (hooks : Hooks S) (v) :
    Implements sys (key hooks v) (fun h => Objects.Compound.Property.key hooks h v) := by
  cases v with
  | primitive d =>
    cases d with
    | text _ => exact Implements.done _
    | _ => exact ObjectEffect.atomic _
  | object _ => exact ObjectEffect.atomic _
  | symbol _ => exact Implements.done _

def capture (expr : A → Code S Q R Objects.Value)
    (toKey : Objects.Value → Code S Q R Key) : List (Field A) → Code S Q R (List (Pending A))
  | [] => .done (.normal [])
  | el :: tail =>
    next (expr el.name) fun v =>
    next (toKey v) fun k =>
    next (capture expr toKey tail) fun ps =>
      .done (.normal (⟨el.isStatic,k,el.init⟩ :: ps))

variable {hooks : Hooks S} {eval : Eval S A} {expr : A → Code S Q R Objects.Value}
  {toKey : Objects.Value → Code S Q R Key}
  {h t : Heap S} {xs : List (Field A)} {ps : List (Pending A)}

def Computes (sys : System (Heap S) Q R) (expr : A → Code S Q R Objects.Value)
    (eval : Eval S A) :=
  ∀ e, Implements sys (expr e) (fun h => eval h e)

def Converts (sys : System (Heap S) Q R) (toKey : Objects.Value → Code S Q R Key)
    (hooks : Hooks S) :=
  ∀ v, Implements sys (toKey v) (fun h => Objects.Compound.Property.key hooks h v)

theorem capture_iff (evaluated : Computes sys expr eval) (keyed : Converts sys toKey hooks)
    (fields) :
    Implements sys (capture expr toKey fields)
      (fun h => Objects.ClassDefinition.capture hooks eval h fields) := by
  induction fields with
  | nil => exact Implements.done _
  | cons el tail ih =>
    simp only [capture,Objects.ClassDefinition.capture]
    apply chain (evaluated el.name)
    intro value
    apply chain (keyed value)
    intro k
    apply chain ih
    intro ps
    exact Implements.done _

theorem captured (evaluated : Computes sys expr eval) (keyed : Converts sys toKey hooks) :
    Runs sys (capture expr toKey xs) h (.normal ps) t ↔
      Objects.ClassDefinition.Captured hooks eval h xs ps t :=
  (capture_iff evaluated keyed _).trans Objects.ClassDefinition.captured_iff

theorem stop_name {el : Field A} {err}
    (failed : Runs sys (expr el.name) h (.throwValue err) t) (tail) :
    Runs sys (capture expr toKey (el :: tail)) h (.throwValue err) t :=
  Runs.bind_iff.mpr ⟨_,_,failed,.done⟩

end JsProof.Flow.FieldSchedule
