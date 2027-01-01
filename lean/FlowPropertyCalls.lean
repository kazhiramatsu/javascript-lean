import FlowPropertyWalk
import FlowSeries
import FlowClassLinearScope
import Test262PropertyEscapes

/-!
The regexp in this fragment has neither sticky nor global state.
Each invocation uses its own cursor. A successful assertion saves the
spelling and polarity without overwriting the caller's scratch space.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.PropertyEscapes.Composition
open Values (Text)
open RegExp.Property Flow Flow.Linear
variable {id : Nat} {neg : Bool} {input : Text}

structure Event where
  alias : String
  negative : Bool
  input : Text
  result : Bool

abbrev Log := List Event
abbrev State := Text × Log

def verify (e : Event) (test : Code Text Bool) : Code State Unit :=
  (Cell.left.nested e.input test).bind fun r =>
    if r.1 = e.result then .read fun s => .write (s.1,e :: s.2) (.done ())
    else .blocked "unexpected regexp result"

variable {s t : State} {e : Event} {check : Code Text Bool}

theorem verify_iff : Runs machine (verify e check) s () t ↔
    (∃ rest, Runs machine check e.input e.result rest) ∧ t = (s.1,e :: s.2) := by
  rw [verify,Runs.bind_iff]
  constructor
  · rintro ⟨⟨b,r⟩,u,op,tail⟩
    rw [runs_iff,Cell.returned] at op
    cases h : effect check e.input with
    | none => rw [h] at op; cases op
    | some pair =>
      rw [h,Option.map_some] at op
      cases op
      split at tail
      · next ok =>
        rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at tail
        exact ⟨⟨r,runs_iff.mpr (by rw [h,← ok])⟩,tail.2.symm⟩
      · cases tail
  · rintro ⟨⟨r,op⟩,rfl⟩
    refine ⟨(e.result,r),s,?_,?_⟩
    · rw [runs_iff,Cell.returned,runs_iff.mp op]
      rfl
    · rw [ite_eq_left rfl]
      exact .read (.write .done)

def call (a : Atom) (txt : Text) (name : String) : Code State Unit :=
  verify ⟨name,a.negative,txt,true⟩ (FlowMatch.plus a)

theorem call_iff {a : Atom} {name} :
    Runs machine (call a input name) s () t ↔
      Matches a input ∧ t = (s.1,⟨name,a.negative,input,true⟩ :: s.2) := by
  rw [call,verify_iff]
  exact and_congr ⟨fun ⟨_,run⟩ => (FlowMatch.matches_iff.mp run).1,
    fun hit => ⟨[],FlowMatch.matches_iff.mpr ⟨hit,rfl⟩⟩⟩ Iff.rfl

def Trace (a : Atom) (txt : Text) (names : List String) (s t : State) : Prop :=
  VM.Trace expansion (VM.start (Series.compile (call a txt) names) s) (VM.start (.done ()) t)

theorem append {a : Atom} {xs ys : List String} :
    Trace a input (xs ++ ys) s t ↔ ∃ u, Trace a input xs s u ∧ Trace a input ys u t :=
  Series.trace_append

def history (a : Atom) (txt : Text) : List String → State → State
  | [],w => w
  | name::names,w => history a txt names (w.1,⟨name,a.negative,txt,true⟩ :: w.2)

theorem trace_iff {names : List String}
    (subset : ∀ name ∈ names, name ∈ (entry id).names) :
    Trace (atom id neg) input names s t ↔
      Calls (atom id neg) input names ∧ t = history (atom id neg) input names s := by
  unfold Trace
  rw [VM.execution_iff]
  induction names generalizing s with
  | nil =>
    rw [Series.empty]
    exact ⟨fun eq => ⟨.done,eq.symm⟩,fun h => h.2.symm⟩
  | cons name names ih =>
    have head : Denotes UCD.catalogue name (atom id neg).table :=
      lookup_denotes (subset name (.head _))
    have tail : ∀ name ∈ names, name ∈ (entry id).names :=
      fun n h => subset n (.tail _ h)
    rw [Series.cons]
    constructor
    · rintro ⟨_,first,following⟩
      obtain ⟨yes,rfl⟩ := call_iff.mp first
      obtain ⟨rest,last⟩ := (ih tail).mp following
      exact ⟨.next head yes rest,last⟩
    · rintro ⟨calls,last⟩
      cases calls with
      | next _ hit rest =>
        exact ⟨_,call_iff.mpr ⟨hit,rfl⟩,(ih tail).mpr ⟨rest,last⟩⟩

theorem whole {a : Atom} {names : List String} (nonempty : names ≠ [])
    (calls : Calls a input names) : Matches a input := by
  cases calls with
  | done => exact (nonempty rfl).elim
  | next _ ok _ => exact ok

end JsProof.Test262.PropertyEscapes.Composition
