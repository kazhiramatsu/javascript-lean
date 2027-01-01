import FlowClassKeyLog

/-! A successful trace identifies every intermediate allocation,
    key conversion, destructive test and optional log comparison
    through the original relational account on exactly that heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldKeys.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (World State put)
open SuperMethod.MethodFlow (Code)
open ClassProcess (Site)
open Flow.Linear.Commands (receipt)
open Values (Text)

def last : Option (List Text) → Code Unit
  | none => .done ()
  | some xs => compareLog xs

theorem last_effect (opt h) : effect (last opt) h = (finish h opt).map receipt := by
  cases opt with
  | none => rfl
  | some xs => exact compare_effect xs h

def compile (p : Program) : Code Unit :=
  (setup p.setup).bind fun _ =>
  (ClassProcess.ProcessFlow.run parts p.items).bind fun site =>
  (Flow.Series.compile (probe site) p.probes).bind fun _ =>
  last p.compare

theorem compiled (p) : effect (compile p) initial = p.run.map receipt := by
  rw [compile,sequence,setup_effect,Program.run]
  cases p.setup.run with
  | none => rfl
  | some h =>
    dsimp only [Option.map_some,receipt,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ClassProcess.ProcessFlow.run_effect matches_runner]
    cases runner.run h p.items with
    | none => rfl
    | some pair =>
      rcases pair with ⟨site,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,probes]
      cases checks site t p.probes with
      | none => rfl
      | some u => exact last_effect p.compare u

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) initial)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {p t} :
    Executed p t ↔ Passed p t :=
  (Flow.Linear.Commands.trace (compiled p)).trans run_iff

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.compare.isSome = helpers ∧ Executed p t

theorem pass_iff {helpers strict effective} :
    Pass helpers strict effective ↔ ClassFieldKeys.Pass helpers strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,kind,h⟩
    exact ⟨ts,p,t,l,r,kind,executed_iff.mpr h⟩

end JsProof.Test262.ClassFieldKeys.KeyFlow
