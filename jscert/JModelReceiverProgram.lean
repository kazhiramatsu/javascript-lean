import JModelReceiverInspect
import JModelBoundProgram

/-!
Compose setup, argument lookup, invocation, result binding and all
observations. Preserve the binding write and implicit global check
as separate operations so later code sees the correct receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Forwarded
open Test262 Test262.ForwardReceiver
open DescriptorScripts (Store V bindName normalObject)
open Objects.Assign (bind_some_iff)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching require require_iff)
variable {s t u w : DescriptorScripts.Store} {p : ForwardReceiver.Program}
  {v x : V} {target : ForwardReceiver.Target} {strict dynamic real : Bool}
  {src input name : String} {q : ForwardReceiver.Observation}

def save (name : String) (v : V) : Code DescriptorScripts.Store Unit :=
  .read fun h => .write (bindName h name v) (.done ())

def finish (strict : Bool) (p : ForwardReceiver.Program) (v : V) : Code DescriptorScripts.Store Unit :=
  match p.invoke.target.origin,p.invoke.result with
  | .implicitGlobal _,some name => (writeGlobal strict name v).bind fun _ => save name v
  | .implicitGlobal _,none => .blocked "Expected an assignment target for the implicit global."
  | _,some name => save name v
  | _,none => .done ()

theorem finished : Runs machine (finish strict p v) s () t ↔
    ForwardReceiver.finish strict p s v = some t := by
  rw [finish,ForwardReceiver.finish]
  cases p.invoke.target.origin with
  | implicitGlobal =>
    cases p.invoke.result with
    | none => exact ⟨fun ok => (by cases ok),fun ok => (by cases ok)⟩
    | some name =>
      constructor
      · intro ok
        obtain ⟨⟨⟩,u,globalWrite,done⟩ := Runs.bind_iff.mp ok
        obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp done))
        exact bind_some_iff.mpr ⟨_,written.mp globalWrite,rfl⟩
      · intro ok
        obtain ⟨_,globalWrite,done⟩ := bind_some_iff.mp ok
        cases done
        exact Runs.bind_iff.mpr ⟨(),_,written.mpr globalWrite,.read (.write .done)⟩
  | _ => cases p.invoke.result <;> exact Flow.Linear.store_iff

def action (strict : Bool) (p : ForwardReceiver.Program) : Code DescriptorScripts.Store V :=
  .read fun h => fetch (argument h p.invoke.arg) fun x =>
    invoke strict p.invoke.target x

theorem action_iff : Runs machine (action strict p) s v t ↔
    ∃ x, argument s p.invoke.arg = some x ∧ Returned strict p.invoke.target s x v t := by
  rw [action,Runs.read_iff,fetching]
  exact exists_congr fun _ => and_congr Iff.rfl returned

def code (real strict : Bool) (p : ForwardReceiver.Program) : Code DescriptorScripts.Store Unit :=
  (prepare real strict p).bind fun _ => (action strict p).bind fun v =>
  (finish strict p v).bind fun _ => Flow.Series.compile checkOne p.checks

theorem run_iff : ReadProgram.Trace (code false strict p) realm () t ↔
    ForwardReceiver.Ran strict p t := by
  rw [ReadProgram.Trace,Flow.VM.execution_iff,code,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,h,init,rest⟩
    obtain ⟨v,u,call,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨x,arg,ok⟩ := action_iff.mp call
    obtain ⟨⟨⟩,w,save,checks⟩ := Runs.bind_iff.mp rest
    exact ⟨h,x,v,u,w,prepared.mp init,arg,ok,finished.mp save,observed.mp checks⟩
  · rintro ⟨h,x,v,u,w,init,arg,call,save,checks⟩
    exact ⟨(),h,prepared.mpr init,Runs.bind_iff.mpr
      ⟨v,u,action_iff.mpr ⟨x,arg,call⟩,Runs.bind_iff.mpr
        ⟨(),w,finished.mpr save,observed.mpr checks⟩⟩⟩

theorem agree (ind : independent p = true) :
    code true strict p = code false strict p := by
  unfold code prepare
  rw [compatible ind]

end JsProof.JSCert.Registered.Forwarded
