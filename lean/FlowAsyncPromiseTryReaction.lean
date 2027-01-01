import FlowAsyncPromiseTryLaunch
import FlowAsyncPromiseMethodReaction
import FlowLinearLaunch
import Test262AsyncPromiseTryHandler

/-!
Dispatch by the actual capabilities selected at launch. Use the native
job plans for adoption and forwarding. The designated checker and host
listener each have their own callback followed by a resolver attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseTryComposition
open AsyncPromiseTry
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Flow.Linear (effect machine expansion fetch insist store)

open Async (Outcome)

def checkResult (client : Client) (r : Outcome) : Small Outcome :=
  .read fun s =>
    let (result,t) := check client s r
    .write t (.done result)

def consume (client : Client) (cap : Pair) (r : Outcome) : Small Unit :=
  .read fun s => .write (s.log (.handler cap.dest r)) <|
    (checkResult client r).bind (PromiseNative.attempt cap)

def notify (cap : Pair) (r : Outcome) : Small Unit :=
  .read fun s => .write (s.log (.handler cap.dest r)) <|
    .read fun t => .write (t.log (.argumentCount 1)) <|
      .read fun u => .write (u.report (hostArgument r)) <|
        PromiseNative.attempt cap Async.unitResult

theorem consume_eq (client : Client) (cap : Pair) (r : Outcome) (s : World) :
    store (consume client cap r) s = AsyncPromiseTry.consume client s cap r := by
  rw [consume,Flow.Linear.store_read,Flow.Linear.store_write,
    Flow.Linear.store_bind,checkResult,effect,AsyncPromiseTry.consume]
  cases check client (s.log (.handler cap.dest r)) r with
  | mk answer t => exact PromiseNative.attempt_eq cap answer t

theorem notify_eq (cap : Pair) (r : Outcome) (s : World) :
    store (notify cap r) s = AsyncPromiseTry.notify s cap r :=
  PromiseNative.attempt_eq cap Async.unitResult (report (s.log (.handler cap.dest r)) r)

def react (f : File) (c : Context) (cap : Pair) (r : Outcome) : Small Unit :=
  if cap = c.notice then notify cap r else
  if some cap = c.checked then consume f.client cap r else .blocked "unknown observer"

theorem react_eq (f : File) (c : Context) (cap : Pair) (r : Outcome) (s : World) :
    store (react f c cap r) s = AsyncPromiseTry.react f c s cap r := by
  rw [react,AsyncPromiseTry.react]
  by_cases notice : cap = c.notice
  · rw [ite_eq_left notice,ite_eq_left notice]
    exact notify_eq ..
  · rw [ite_eq_right notice,ite_eq_right notice]
    by_cases checked : some cap = c.checked
    · rw [ite_eq_left checked,ite_eq_left checked]
      exact consume_eq ..
    · rw [ite_eq_right checked,ite_eq_right checked]
      rfl

def handler (f : File) (c : Context) : Job → Small Unit
  | (.reaction cap _,r) => react f c cap r
  | j => PromiseMethodComposition.handle j

theorem handler_eq (f : File) (c : Context) (job : Job) (s : World) :
    store (handler f c job) s = handle f c s job := by
  obtain ⟨tag,r⟩ := job
  cases tag with
  | reaction cap link => exact react_eq f c cap r s
  | assimilate d v m =>
    exact PromiseNative.changed (PromiseMethodComposition.handle_exact s (.assimilate d v m,r))
  | forward p q =>
    exact PromiseNative.changed (PromiseMethodComposition.handle_exact s (.forward p q,r))
  | restore p v =>
    exact PromiseNative.changed (PromiseMethodComposition.handle_exact s (.restore p v,r))

def processor (f : File) (c : Context) : LinearJobs.Processor World Job where
  fifo := engine f c
  handle := handler f c
  job j s t := by
    change _ ↔ handle f c s j = some t
    rw [Flow.Linear.store_effect,handler_eq]
    cases handle f c s j <;> constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.AsyncPromiseTryComposition
