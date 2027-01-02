import FlowClassExecRequest
import FlowClassRegExpStepCompare

/-! Thread both generator phase and heap between requests. The final
    phase predicate is an explicit property of the caller. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpActions.TurnFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding)
open RegExpSteps.StepFlow (Schedule front)
open RegExpExec (Phase)
open StringScripts (World State)
open StringScripts.StringFlow (V Code)
variable {A : Type} {phase : Phase} {h t : World} {x : A} {r : Reply}
  {xs ys : List A} {p : Schedule}

abbrev Turn (A : Type) := Padding → Phase → A → Code Reply

def Consistent (turn : Turn A) : Prop :=
  ∀ {pad phase x h r t}, Runs machine (turn pad phase x) h r t → t = r.heap

def walk (turn : Turn A) (finish : Phase → Bool) (p : Schedule) (phase : Phase) :
    List A → Code Unit
  | [] => expectTrue (finish phase)
  | x::xs => (turn (front p) phase x).bind fun r => walk turn finish p.tail r.phase xs

def Trace (turn : Turn A) (finish : Phase → Bool) (p : Schedule) (phase : Phase)
    (h : World) (xs : List A) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (walk turn finish p phase xs) h)
    (Flow.VM.start (.done ()) t)

variable {turn : Turn A} {finish : Phase → Bool}

theorem empty :
    Trace turn finish p phase h [] t ↔ finish phase = true ∧ t = h := by
  rw [Trace,Flow.VM.execution_iff,walk]
  exact (Confirms.test ..).run

theorem cons (ok : Consistent turn) :
    Trace turn finish p phase h (x :: xs) t ↔
      ∃ r, Runs machine (turn (front p) phase x) h r r.heap ∧
        Trace turn finish p.tail r.phase r.heap xs t := by
  rw [Trace,Flow.VM.execution_iff,walk,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,called,tail⟩
    cases ok called
    exact ⟨r,called,Flow.VM.execution_iff.mpr tail⟩
  rintro ⟨r,called,tail⟩
  exact ⟨r,r.heap,called,Flow.VM.execution_iff.mp tail⟩

theorem any_cons (ok : Consistent turn) :
    (∃ p, Trace turn finish p phase h (x :: xs) t) ↔
      ∃ r, (∃ pad, Runs machine (turn pad phase x) h r r.heap) ∧
        ∃ ps, Trace turn finish ps r.phase r.heap xs t := by
  constructor
  · rintro ⟨p,run⟩
    obtain ⟨r,called,tail⟩ := (cons ok).mp run
    exact ⟨r,⟨_,called⟩,_,tail⟩
  rintro ⟨r,⟨pad,called⟩,ps,tail⟩
  exact ⟨pad::ps,(cons ok).mpr ⟨r,called,tail⟩⟩

end JsProof.Test262.RegExpActions.TurnFlow
