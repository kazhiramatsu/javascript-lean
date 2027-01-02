import JModelArraySetterCallback

/-! Callback invocation enters the chosen frame after recording the
receiver. Without a declaration only a literal empty function can run. -/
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
open Test262.CallbackScripts (Frame Table Part Operand)
open Objects.ArrayCallback (Invocation boolean truth)
variable {f : Frame} {fs : Table} {c : CallbackScripts.Call}

open CallbackScripts (Callback lookupCode invokeCallback)
open SearchEffects (note findBody)

def enter (id : ObjectId) (call : Invocation) (cb : Callback) : ResultCode V :=
  .read fun h => .write (note h id call.thisArg) <|
    (block ⟨cb.params,call⟩ cb.body).bind fun flow => .done (flow.getD (.normal .undef))

theorem entered (id call cb h) :
    effect (enter id call cb) h = Callback.run h id call cb := by
  rw [enter,effect,effect,sequence,block_effect,Callback.run]
  dsimp only
  cases cb.body.eval ⟨cb.params,call⟩ (note h id call.thisArg) <;> rfl

def invoke (fs : Table) (call : Invocation) : ResultCode V :=
  match call.callback with
  | .object id =>
    match lookupCode fs id with
    | some cb => enter id call cb
    | none => .read fun h =>
      match findBody h id with
      | some (.simple ⟨[],.normal (.scalar (.constant .undef))⟩) =>
        .write (note h id call.thisArg) (.done (.normal .undef))
      | _ => .blocked "unsupported callback object"
  | _ => .blocked "callback is not an object"

theorem invoke_effect (fs call h) : effect (invoke fs call) h = invokeCallback fs h call := by
  rw [invoke,invokeCallback]
  cases call.callback with
  | object id =>
    dsimp only
    cases lookupCode fs id with
    | some cb =>
      dsimp only
      rw [entered]
    | none =>
      dsimp only
      rw [effect]
      cases findBody h id with
      | none => rfl
      | some b =>
        cases b with
        | simple p =>
          obtain ⟨xs,last⟩ := p
          cases xs with
          | cons => rfl
          | nil =>
            cases last with
            | normal a =>
              cases a with
              | scalar s =>
                cases s with
                | constant d => cases d <;> rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl
        | _ => rfl
  | _ => rfl

theorem invoked {id cb out} {call : Invocation}
    (target : call.callback = Objects.Value.object id) (known : lookupCode fs id = some cb) :
    Runs machine (invoke fs call) h out t ↔
      ∃ flow, Runs machine (block ⟨cb.params,call⟩ cb.body) (note h id call.thisArg) flow t ∧
        out = flow.getD (.normal .undef) := by
  rw [invoke,target]
  dsimp only
  rw [known]
  change Runs _ (enter id call cb) _ _ _ ↔ _
  rw [enter,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨flow,_,first,done⟩
    cases done
    exact ⟨_,first,rfl⟩
  · rintro ⟨_,first,rfl⟩
    exact ⟨_,_,first,.done⟩

end JsProof.JSCert.Registered.ArraySetterVM
