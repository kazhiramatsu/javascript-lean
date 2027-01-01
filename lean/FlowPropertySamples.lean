import FlowPropertyCalls

/-!
The required capacity and the membership of each supplied code point
are properties of the input. A whole-string match follows from the
first actual alias call. Arbitrary helper chunk boundaries are justified
by equality of the resulting UTF-16 stream.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.PropertyEscapes.Composition
open Values (Text)
open RegExp.Property Flow Flow.Linear
variable {id : Nat} {neg : Bool} {input : Text}

variable {b : Block} {last : Option Block} {s t : State}

structure Input (id : Nat) (neg : Bool) (b : Block) : Prop where
  capacity : Text.Representable (text b.points)
  each : ∀ n ∈ b.points, (atom id neg).accepts n

def sample (id : Nat) (neg : Bool) (b : Block) : Code State Unit :=
  Series.compile (call (atom id neg) (text b.points)) (entry id).names

def finish (id : Nat) (neg : Bool) (b : Block) (s : State) : State :=
  history (atom id neg) (text b.points) (entry id).names s

theorem sample_iff (existsName : (entry id).names ≠ []) :
    Input id neg b ∧ Runs machine (sample id neg b) s () t ↔
      Checked id neg b ∧ t = finish id neg b s := by
  have runs : Runs machine (sample id neg b) s () t ↔
      Calls (atom id neg) (text b.points) (entry id).names ∧ t = finish id neg b s :=
    VM.execution_iff.symm.trans (trace_iff (id := id) (neg := neg) fun _ mem => mem)
  rw [runs]
  constructor
  · rintro ⟨conditions,calls,final⟩
    have hit := whole existsName calls
    refine ⟨⟨⟨b.sequence,conditions.capacity,hit,conditions.each,?_⟩,calls⟩,final⟩
    intro parts joins
    rw [chunked,joins]
    exact hit
  · rintro ⟨ok,final⟩
    exact ⟨⟨ok.string.capacity,ok.string.each⟩,ok.calls,final⟩

def permitted (id : Nat) : Option Block → Prop
  | some block => Input id true block
  | none => (entry id).names = ["Any"]

def emptyTest (id : Nat) : Code State Unit :=
  verify ⟨"Any",true,[],false⟩ (FlowMatch.step (atom id true))

def exclude (id : Nat) : Option Block → Code State Unit
  | some block => sample id true block
  | none => emptyTest id

def finalState (id : Nat) : Option Block → State → State
  | some block,w => finish id true block w
  | none,w => (w.1,⟨"Any",true,[],false⟩ :: w.2)

theorem empty_iff :
    Runs machine (emptyTest id) s () t ↔
      (∀ r, ¬ Consume (atom id true) [] r) ∧ t = finalState id none s := by
  rw [emptyTest,verify_iff]
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨_,miss⟩
    intro rest accepted
    have yes := FlowMatch.step_iff.mpr accepted
    cases (Effect.Implements.unique (implements _) miss yes).1
  · intro empty
    exact ⟨_,FlowMatch.rejection.mpr empty⟩

theorem exclude_iff (existsName : (entry id).names ≠ []) :
    permitted id last ∧ Runs machine (exclude id last) s () t ↔
      Last id last ∧ t = finalState id last s := by
  cases last with
  | some block =>
    rw [exclude,permitted,sample_iff existsName]
    exact and_congr ⟨Last.more, fun ran => by cases ran; assumption⟩ Iff.rfl
  | none =>
    rw [exclude,permitted,empty_iff]
    constructor
    · rintro ⟨names,miss,final⟩
      have member : "Any" ∈ (entry id).names := by rw [names]; exact .head _
      exact ⟨.empty names (lookup_denotes member) miss,final⟩
    · rintro ⟨run,final⟩
      cases run with
      | empty names _ miss => exact ⟨names,miss,final⟩

end JsProof.Test262.PropertyEscapes.Composition
