import FlowClassParentTrial
import FlowClassParentAfter

/-! For a member expression the receipt contains two VM derivations.
    One executes the body checks from the original test. The other
    performs the corresponding method invocation, getter or assignment
    with the script's strictness and yields the same final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)

def initial : Program → World
  | .early _ => SuperErrors.initial
  | _ => Delete.initial

def compile : Program → Code Unit
  | .early want => guardEarly want
  | .after d => construct d
  | .member p => probe p

theorem compiled (strict p) :
    effect (compile p) (initial p) = (p.run strict).map fun t => ((),t) := by
  cases p with
  | early want => exact guard_effect want
  | after d => exact construct_effect d
  | member p => exact probe_effect p

def Access (strict : Bool) (h : World) : Program → Prop
  | .member p =>
      Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (external strict p) Delete.initial)
        (Flow.VM.start (.done (.normal (num p.observed))) h)
  | _ => True

def Execution (strict : Bool) (p : Program) (h : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (initial p))
    (Flow.VM.start (.done ()) h) ∧ Access strict h p

theorem required {strict p h} (ok : Passed strict p h) : Access strict h p := by
  cases p with
  | member t => exact external_trace (p := t) (strict := strict) ok
  | _ => trivial

theorem execution_iff {strict p h} :
    Execution strict p h ↔ Passed strict p h := by
  rw [Execution,Flow.Linear.trace_iff,compiled strict]
  constructor
  · rintro ⟨same,_⟩
    rw [← run_iff]
    cases got : p.run strict with
    | none => rw [got] at same; cases same
    | some t => rw [got] at same; cases same; rfl
  · intro ok
    rw [run_iff.mpr ok]
    exact ⟨rfl,required ok⟩

theorem unique {strict p h t} (a : Execution strict p h) (b : Execution strict p t) :
    h = t := (execution_iff.mp a).unique (execution_iff.mp b)

theorem checked_iff {strict : Bool} {p : Program} :
    p.check strict = true ↔ ∃ h, Execution strict p h := by
  rw [check_iff]
  exact ⟨fun ⟨_,ok⟩ => ⟨_,execution_iff.mpr ok⟩,fun ⟨_,ok⟩ => ⟨_,execution_iff.mp ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Execution strict p h

theorem pass_iff {strict effective} : Pass strict effective ↔ ClassSuper.Pass strict effective := by
  constructor
  · rintro ⟨_,_,_,tokens,parsed,trace⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mp trace⟩
  · rintro ⟨_,_,_,tokens,parsed,passed⟩
    exact ⟨_,_,_,tokens,parsed,execution_iff.mpr passed⟩

end JsProof.Test262.ClassSuper.ParentFlow
