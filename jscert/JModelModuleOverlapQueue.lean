import JModelModuleLogic
import JModelModuleStep
import Test262ModuleOverlapQueue
import Test262ModuleTraversalRun

/-!
Run all seven queue phases for each choice of early or late host
settlement. The final report is legal only for an empty, handled queue
with a resolved outcome at every allocated capability.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OverlapQueue
open Test262 ModuleOverlap.Queue
open ModuleStep (changeState)
open Flow (System Runs Plan)

variable {W A B : Type} {sys : System (Q × W) A B} {c : Choices}
  {t : Q} {w z : W}

def openQueue (early : Bool) (q : Q) : Option Q := do
  let q ← q.subscribe gateExecution .propagate
  let q ← q.subscribe gate .resume
  let q ← q.subscribe firstLink .right
  let q ← q.subscribe secondLink .release
  let q ← q.subscribe thirdLink .inspectLog
  let q ← q.subscribe fourthLink .report
  attach q started .middle ModuleImportReaction.normal early

theorem setup_exact (early : Bool) : openQueue early engine = setup early := rfl

def protocolSteps (c : Choices) : Plan (Q × W) A B Unit :=
  (changeState (openQueue c.startFirst)).bind fun _ =>
  (changeState fun q => middle q c.middleFirst).bind fun _ =>
  (changeState fun q => attachRight q c.signalFirst).bind fun _ =>
  (changeState release).bind fun _ =>
  (changeState resumed).bind fun _ =>
  (changeState fun q => deliver q c.lastFirst).bind fun _ =>
  changeState finish

def finalState (c : Choices) : Option Q := do
  let q ← setup c.startFirst
  let q ← middle q c.middleFirst
  let q ← attachRight q c.signalFirst
  let q ← release q
  let q ← resumed q
  let q ← deliver q c.lastFirst
  finish q

theorem steps_iff : Runs sys (protocolSteps c) (engine,w) () (t,z) ↔
    finalState c = some t ∧ w = z :=
  ModuleStep.Models.next (ModuleStep.step (f:=openQueue c.startFirst))
    (ModuleStep.Models.next (ModuleStep.step (f:=fun q => middle q c.middleFirst))
    (ModuleStep.Models.next (ModuleStep.step (f:=fun q => attachRight q c.signalFirst))
    (ModuleStep.Models.next (ModuleStep.step (f:=release))
    (ModuleStep.Models.next (ModuleStep.step (f:=resumed))
    (ModuleStep.Models.next (ModuleStep.step (f:=fun q => deliver q c.lastFirst))
      (ModuleStep.step (f:=finish)))))))

def order : List Turn := [.launch,.middle,.right,.release,.ancestors,.join,.observe]

theorem resume_at {D E F : Type} (x : Option D) (f : D → Option E) (k : E → Option F)
    (g : D → Option F) (parts : ∀ d, (f d).bind k = g d) :
    (x.bind f).bind k = x.bind g := by
  cases x with
  | none => rfl
  | some d => exact parts d

theorem result (c : Choices) :
    trace c = (do let t ← finalState c; guard (quiet t); return order) := by
  symm
  unfold finalState trace
  repeat' (apply resume_at; intro)
  rfl

def Completed (sys : System (Q × W) A B) (w : W) (c : Choices) :=
  ∃ t, Runs sys (protocolSteps c) (engine,w) () (t,w) ∧ quiet t = true

theorem guarded (ok : Bool) :
    (do guard ok; return order : Option (List Turn)) = some order ↔ ok = true := by
  cases ok with
  | true => exact iff_of_true rfl rfl
  | false => constructor <;> intro h <;> cases h

theorem completed_iff : Completed sys w c ↔ trace c = some order := by
  rw [result]
  constructor
  · rintro ⟨t,h,done⟩
    rw [(steps_iff.mp h).1]
    exact (guarded _).mpr done
  · intro h
    obtain ⟨t,steps,last⟩ := Objects.Assign.bind_some_iff.mp h
    exact ⟨t,steps_iff.mpr ⟨steps,rfl⟩,(guarded _).mp last⟩

theorem handled (h : Completed sys w c) :
    ∃ t, Runs sys (protocolSteps c) (engine,w) () (t,w) ∧
      t.queue = [] ∧ t.unhandled = [] ∧ ∀ i < t.fresh, resolved t i = true := by
  obtain ⟨t,run,done⟩ := h
  simp only [quiet,Bool.and_eq_true,List.isEmpty_iff] at done
  exact ⟨t,run,done.1.1,done.1.2,
    fun i h => ModuleTraversal.every done.2 i (ModuleLogic.ordinal h)⟩

end JsProof.JSCert.Registered.OverlapQueue
