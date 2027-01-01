import FlowClassPoisonMethodRun
import FlowClassPoisonArrayRun

/-! Universal quantification over the legacy layout is preserved.
    Each concrete execution starts before the installation step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperPoison.PoisonFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout Dispatcher)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def compile (annex : Bool) (p : Program) : Code Unit :=
  let mode : LayoutMode := ⟨annex,p.side⟩
  (install mode p.message).bind fun
    | .normal _ => match p.probe with
      | .object source expected tag => probe mode p.message source expected tag
      | .array n expected => array mode p.message n expected
    | _ => .blocked "accessor installation failed"

theorem compiled (annex p) :
    effect (compile annex p) CompoundEnv.initial = (p.run annex).map receipt := by
  rw [compile]
  dsimp only
  rw [sequence,install_effect,Program.run]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  cases p.probe with
  | object => exact probe_effect ..
  | array => exact array_effect ..

def Executed (annex : Bool) (p : Program) (w : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile annex p) CompoundEnv.initial) (Flow.VM.start (.done ()) w)

theorem executed_iff {annex p w} : Executed annex p w ↔ LayoutPass annex p w :=
  (Flow.Linear.Commands.trace (compiled annex p)).trans run_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    ∀ annex, ∃ w, Executed annex p w

theorem pass_iff {strict effective} :
    Pass strict effective ↔ SuperPoison.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,both⟩
    refine ⟨ts,p,l,r,fun annex => ?_⟩
    obtain ⟨w,ok⟩ := both annex
    exact ⟨w,executed_iff.mp ok⟩
  · rintro ⟨ts,p,l,r,both⟩
    refine ⟨ts,p,l,r,fun annex => ?_⟩
    obtain ⟨w,ok⟩ := both annex
    exact ⟨w,executed_iff.mpr ok⟩

end JsProof.Test262.SuperPoison.PoisonFlow
