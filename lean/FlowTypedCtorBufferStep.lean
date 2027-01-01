import FlowTypedCtorBufferClaim

/-!
The first argument must select the object constructor path before
any offset effect. Each assertion produces one completion event and
retains the entire post-conversion state for the next constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


open TypedArrays.Entry (First Path Enter gate gate_iff)

def enter (target : Option ObjectId) (arg : First) :
    Code State (Except DataViews.Error Path) :=
  .done (gate target arg)

theorem enter_iff {target : Option ObjectId} {arg : First} {r : Except DataViews.Error Path} :
    Trace (enter target arg) s r t ↔ Enter target arg r ∧ s = t := by
  rw [Trace,enter,Flow.VM.execution_iff,Flow.Runs.done_iff,gate_iff]

def invoke (e : Element) (b : Backing) (c : Call) : Code State Answer :=
  (enter (some (address .constructor e)) (.object bufferId)).bind fun arg =>
    match arg with
    | .ok (.input i) => Flow.Linear.require (i = bufferId) (create e b c)
    | _ => .blocked "expected the buffer constructor branch"

theorem invoke_iff :
    Trace (invoke e b c) s out t ↔
      Enter (some (address .constructor e)) (.object bufferId) (.ok (.input bufferId)) ∧
      c.Converted e b ∧ Constructed (c.input e b) targetId s (out,t) := by
  rw [and_iff_right Enter.object,and_iff_right (c.converted e b)]
  change Trace (Flow.Linear.require (bufferId = bufferId) (create e b c)) s out t ↔ _
  rw [Flow.Linear.require,ite_eq_left rfl,create_iff]

def step (e : Element) (b : Backing) (x : Check) : Code State Answer :=
  (invoke e b x.call).bind fun result =>
    (compare x.claim result).bind fun _ => .done result

structure Observed (e : Element) (b : Backing) (x : Check) (s : State)
    (out : Answer) (t : State) : Prop where
  path : Enter (some (address .constructor e)) (.object bufferId) (.ok (.input bufferId))
  args : x.call.Converted e b
  made : Constructed (x.call.input e b) targetId s (out,t)
  assertion : Satisfied e t x.claim out

theorem step_iff : Trace (step e b x) s out t ↔ Observed e b x s out t := by
  rw [step,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨actual,mid,first,tail⟩
    obtain ⟨path,args,made⟩ := invoke_iff.mp (Flow.VM.execution_iff.mpr first)
    obtain ⟨⟨⟩,last,assertion,done⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,ok⟩ := (compare_iff made).mp (Flow.VM.execution_iff.mpr assertion)
    cases done
    exact ⟨path,args,made,ok⟩
  · intro ok
    exact ⟨out,t,Flow.VM.execution_iff.mp (invoke_iff.mpr ⟨ok.path,ok.args,ok.made⟩),
      Flow.Runs.bind_iff.mpr ⟨(),t,
        Flow.VM.execution_iff.mp ((compare_iff ok.made).mpr ⟨rfl,ok.assertion⟩),.done⟩⟩

end JsProof.Test262.TypedCtorBufferComposition
