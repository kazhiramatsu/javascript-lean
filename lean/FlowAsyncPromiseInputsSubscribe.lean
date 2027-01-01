import FlowAsyncPromiseInputsArray
import FlowAsyncPromiseMethodScript
import Test262AsyncPromiseInputsLaunch

/-!
Prefix commands run before the watcher is installed. A direct watcher
reports to its host itself. For a never-settled race the caller launches
an independent chain with two forwarding reactions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (save save_eq chain chain_eq listen listen_eq)

def statements (xs : List PromiseMethod.Statement) : Code Unit :=
  lift (PromiseMethodComposition.scriptCode xs)

theorem statements_eq (xs : List PromiseMethod.Statement) (s : State) :
    store (statements xs) s = (PromiseMethod.scriptRun s.world xs).map s.replace := by
  rw [statements,lift_store,PromiseNative.changed (PromiseMethodComposition.script_exact ..)]

def prepare (f : File) : Code Origin :=
  (statements f.setup).bind fun _ => (input f.op f.source).bind fun o =>
    (save (.promise o.cap.dest) f.save).bind fun _ => .done o

theorem prepare_eq (f : File) :
    effect (prepare f) (root f) = prefixRun f := by
  rw [prepare,Flow.Linear.resume,statements_eq,prefixRun]
  cases PromiseMethod.scriptRun (root f).world f.setup with
  | none => rfl
  | some w =>
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,input_eq]
    cases acquire ((root f).replace w) f.op f.source with
    | none => rfl
    | some p =>
      obtain ⟨o,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,save_eq]
      cases AsyncPromiseOrder.store t (.promise o.cap.dest) f.save <;> rfl

def heartbeat : Code Unit :=
  (lift (PromiseMethodComposition.start (.immediate false PromiseMethod.undefined))).bind fun i =>
    (chain (.promise i) [marker,marker,hostLink]).bind fun _ => .done ()

theorem heartbeat_eq (s : State) :
    store heartbeat s = pulse s := by
  rw [heartbeat,Flow.Linear.store_bind,lift_eq,PromiseNative.head_eq,pulse]
  cases PromiseMethod.start s.world (.immediate false PromiseMethod.undefined) with
  | none => rfl
  | some p =>
    obtain ⟨i,w⟩ := p
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.store_bind,chain_eq]
    cases AsyncPromiseOrder.chain (s.replace w) (.promise i) [marker,marker,hostLink] with
    | none => rfl
    | some p => cases p; rfl

def independent : Client → Code Unit
  | .pending => heartbeat
  | .inspect .. => .done ()

theorem independent_eq (client : Client) (s : State) :
    store (independent client) s = finishSetup s client := by
  cases client with
  | pending => exact heartbeat_eq s
  | inspect => rfl

def notice (c : Context) (direct : Bool) : Code Unit :=
  if direct then .done () else listen c.watcher.dest (.client hostLink)

theorem notice_eq (c : Context) (b : Bool) (s : State) :
    store (notice c b) s = postLink s c b := by
  cases b with
  | true => rfl
  | false => exact listen_eq ..

end JsProof.Test262.AsyncPromiseInputsComposition
