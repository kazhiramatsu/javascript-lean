import FlowClassTailVerify

/-! Reuse the creation command machine and its declaration pass,
    extending execution with branches, ordered loops and optional
    destructive helper observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreateTail.TailFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectCreate (World address evaluate assign hooks postInc record quietChain)
open ObjectCreate.CreateFlow (Code)
open Flow.Linear (effect machine sequence fetch insist isolate effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def instruction (helper : Bool) : Command → Code Unit
  | .ordinary c => ObjectCreate.CreateFlow.instruction c
  | .verify x field e c => insist helper (probe x field e c)
  | .branch condition x v =>
    (ObjectCreate.CreateFlow.expression condition).bind fun result =>
    if ObjectBox.truth result then ObjectCreate.CreateFlow.update x (flag v) else .done ()
  | .loop x src body => enumerate x src body

theorem instruction_effect (helper c h) :
    effect (instruction helper c) h = (step helper h c).map receipt := by
  cases c with
  | ordinary c => exact ObjectCreate.CreateFlow.instruction_effect c h
  | verify x field e c =>
    rw [instruction,step]
    apply allow
    exact fun _ => verified _ _ _ _ _
  | branch condition x v =>
    rw [instruction,sequence,ObjectCreate.CreateFlow.expression_effect,step]
    cases evaluate h condition with
    | none => rfl
    | some pair =>
      rcases pair with ⟨result,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases ObjectBox.truth result with
      | true => exact ObjectCreate.CreateFlow.updated x (flag v) t
      | false => rfl
  | loop x src body => exact enumerated x src body h

theorem stepped {helper c h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (instruction helper c) h)
      (Flow.VM.start (.done ()) t) ↔ Step helper h c t :=
  (Flow.Linear.Commands.trace (instruction_effect helper c h)).trans step_iff

def commands (helper : Bool) := Flow.Series.compile (instruction helper)

theorem commands_effect (helper cs h) :
    effect (commands helper cs) h = (execute helper h cs).map receipt :=
  Flow.Linear.Commands.series (run := step helper) (walk := execute helper)
    (instruction_effect helper) (fun _ => rfl) (fun _ _ _ => rfl) _ _

theorem ran {helper cs h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands helper cs) h)
      (Flow.VM.start (.done ()) t) ↔ Ran helper h cs t :=
  (Flow.Linear.Commands.trace (commands_effect helper cs h)).trans execute_iff

theorem append {helper cs ds h t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (commands helper (cs ++ ds)) h)
      (Flow.VM.start (.done ()) t) ↔ ∃ u, Ran helper h cs u ∧ Ran helper u ds t := by
  rw [commands,Flow.Series.trace_append]
  constructor
  · rintro ⟨u,a,b⟩; exact ⟨u,ran.mp a,ran.mp b⟩
  · rintro ⟨u,a,b⟩; exact ⟨u,ran.mpr a,ran.mpr b⟩

def compile (helper : Bool) (p : Program) : Code Unit :=
  (ObjectCreate.CreateFlow.install p.declarations).bind fun _ => commands helper p.commands

theorem compiled (helper : Bool) (p : Program) :
    effect (compile helper p) ObjectCreate.initial = (p.run helper).map receipt :=
  Flow.Linear.Framed.then_heap (ObjectCreate.CreateFlow.install_effect p.declarations _)
    (g := fun h => execute helper h p.commands) (commands_effect helper p.commands)

def Executed (helper : Bool) (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile helper p) ObjectCreate.initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {helper p t} :
    Executed helper p t ↔ ∃ h, ObjectCreate.Prepared ObjectCreate.initial p.declarations h ∧
      Ran helper h p.commands t :=
  (Flow.Linear.Commands.trace (compiled helper p)).trans run_iff

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.relevant helper = true ∧ Executed helper p t

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ObjectCreateTail.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,focus,done⟩
    obtain ⟨h,a,b⟩ := executed_iff.mp done
    exact ⟨ts,p,l,r,focus,h,t,a,b⟩
  · rintro ⟨ts,p,l,r,focus,h,t,a,b⟩
    exact ⟨ts,p,t,l,r,focus,executed_iff.mpr ⟨h,a,b⟩⟩

end JsProof.Test262.ObjectCreateTail.TailFlow
