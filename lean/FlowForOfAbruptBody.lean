import FlowForOfGenerator
import Test262ForOfLoop

/-!
A counter assignment precedes the first statement. Catch sees the store
at the throw, and finally runs against the handler poststate. Statement
sequencing fills empty completions and skips unreachable poison throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfAbruptComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Act Region Exit Scalar Counters Cursor Scope Loop LoopResult Fault followed)
open ForOfComposition (Profile Actions Execution generator generator_model execution_iff run run_eq)
variable {s t : Counters} {e : Exit} {p : Loop} {r : LoopResult}


def follow {W : Type} (first : Exit) (next : Code W Exit) : Code W Exit :=
  match first with
  | .normal slot => next.bind fun result => .done (result.fill slot)
  | abrupt => .done abrupt

theorem follow_eq {W : Type} (first last : Exit) (s : W) :
    effect (follow first (.done last)) s = some (followed first last,s) := by
  cases first <;> rfl

def increment : Code Counters Exit :=
  .read fun s => .write (s.log (.increment s.i)) (
    .read fun t => .write {t with i := t.i + 1} (.done (.normal (some (.num s.i)))))

def action : Act → Code Counters Exit
  | .nothing => .done ForOf.blank
  | .raise error => .done (.raised error)
  | .count transfer trailing =>
    increment.bind fun first =>
      (follow first (.done transfer)).bind fun pending => follow pending (.done (.raised trailing))

theorem action_eq (a : Act) (s : Counters) : effect (action a) s = some (a.run s) := by
  cases a with
  | count e trailing =>
    have inc : effect increment s = some (.normal (some (.num s.i)),s.bump) := rfl
    rw [action,sequence,inc]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,follow_eq]
    exact follow_eq ..
  | _ => rfl

def handler (catchBody : Option Act) (pending : Exit) : Code Counters Exit :=
  match pending,catchBody with
  | .raised err,some a => .read fun s => .write (s.log (.caught err)) (action a)
  | _,_ => .done pending

theorem handler_eq (recover : Option Act) (pending : Exit) (s : Counters) :
    effect (handler recover pending) s = some (ForOf.handler recover (pending,s)) := by
  cases pending with
  | raised err =>
    cases recover with
    | none => rfl
    | some a => exact action_eq a (s.log (.caught err))
  | _ => rfl

def finallyCode (cleanup : Option Act) (pending : Exit) : Code Counters Exit :=
  match cleanup with
  | none => .done pending
  | some a => .read fun s => .write (s.log .finallyBlock) (
    (action a).bind fun result => .done (ForOf.finallyExit pending result))

theorem finally_eq (cleanup : Option Act) (pending : Exit) (s : Counters) :
    effect (finallyCode cleanup pending) s = some (ForOf.onExit cleanup (pending,s)) := by
  cases cleanup with
  | none => rfl
  | some a =>
    rw [finallyCode,effect,effect,sequence,action_eq];rfl

def block : Region → Code Counters Exit
  | .direct a => action a
  | .guarded attempt recover cleanup trailing =>
    ((action attempt).bind (handler recover)).bind fun result =>
    (finallyCode cleanup result).bind fun last =>
      follow (last.fill (some .undef)) (.done (.raised trailing))

theorem block_eq (region : Region) (s : Counters) :
    effect (block region) s = some (region.eval s) := by
  cases region with
  | direct a => exact action_eq a s
  | guarded attempt recover cleanup trailing =>
    rw [block,sequence,sequence,action_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [handler_eq]
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,finally_eq]
    exact follow_eq ..

def body (region : Region) : ForOfComposition.BodyCode Counters :=
  fun value _ => .read fun s => .write (s.put value) (block region)

theorem acts (region : Region) : ForOfComposition.Acts (body region) region.body :=
  fun value _ s => block_eq region (s.put value)

end JsProof.Test262.ForOfAbruptComposition
