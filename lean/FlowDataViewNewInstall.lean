import FlowDataViewNewCandidate

/-!
Allocation executes only after a candidate is available. A later
failure retains prototype lookup effects and any allocation. Every
successful allocation is followed by a second capacity observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewCreation
open Objects DataViews Construction Flow.Linear
open DataViewFlow (Trace Coerce Converts)
variable {S : Type} {s t : S} {input : Input S} {offset : Coerce S Nat}
  {count : Option (Coerce S Nat)} {create : Coerce S Created} {allocate : Allocate S}


def finalCheck (input : Input S) (p : Candidate) (a : Created) :
    Code S (Except Fault Construction.View) :=
  .read fun h => match input.observe h p.slot.buffer with
    | .detached => .done (.error .detachedAfter)
    | .live bytes =>
      if p.slot.offset ≤ bytes then
        if p.endByte ≤ bytes then .done (.ok ⟨a,p.slot⟩)
        else .done (.error .finalLength)
      else .done (.error .finalOffset)

theorem final_eq (input : Input S) (p : Candidate) (a : Created) (s : S) :
    effect (finalCheck input p a) s = some (install p a (input.observe s p.slot.buffer),s) := by
  rw [finalCheck,effect,Construction.install.eq_def]
  cases input.observe s p.slot.buffer with
  | detached => rfl
  | live size =>
    dsimp only
    split
    · split <;> rfl
    · rfl

def initializeView (input : Input S) (offset : Coerce S Nat) (count : Option (Coerce S Nat))
    (create : Coerce S Created) : Code S (Except Fault Construction.View) :=
  (first input offset count).bind fun
    | .error e => .done (.error e)
    | .ok p => create.bind fun
      | .error e => .done (.error (.prototype e))
      | .ok a => finalCheck input p a

theorem initialize_eq (idx : Converts offset input.offset) (len : Counts count input.count)
    (made : Converts create allocate) (s : S) :
    effect (initializeView input offset count create) s = some (Construction.run input allocate s) := by
  rw [initializeView,Flow.Linear.sequence,first_eq idx len,Construction.run]
  cases beginView input s with
  | mk result mid =>
    cases result with
    | error => rfl
    | ok p =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.sequence,made]
      cases allocate mid with
      | mk result last =>
        cases result with
        | error => rfl
        | ok obj => exact final_eq input p obj last

theorem constructs (idx : Converts offset input.offset) (len : Counts count input.count)
    (made : Converts create allocate) {answer : Except Fault Construction.View} :
    Trace (initializeView input offset count create) s answer t ↔
    Constructs input allocate s (answer,t) := by
  rw [Trace,trace_iff,initialize_eq idx len made,Option.some.injEq,constructs_iff]

theorem bypass {e : Fault} (failed : Trace (first input offset count) s (.error e) t)
    (create : Coerce S Created) : Trace (initializeView input offset count create) s (.error e) t := by
  rw [Trace,trace_iff,initializeView,Flow.Linear.sequence,trace_iff.mp failed]
  rfl

theorem rechecked {p : Candidate} {a : Created} {u : S} {answer : Except Fault Construction.View}
    (ready : Trace (first input offset count) s (.ok p) t) (made : Trace create t (.ok a) u) :
    Trace (initializeView input offset count create) s answer u ↔
      Installed p a (input.observe u p.slot.buffer) answer := by
  rw [Trace,trace_iff,initializeView,Flow.Linear.sequence,trace_iff.mp ready]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,trace_iff.mp made]
  dsimp only [Bind.bind,Option.bind]
  rw [final_eq,Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,installed_iff]

end JsProof.Test262.DataViewCreation
