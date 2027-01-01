import FlowClassReflectDispatch

/-! A Reflect script executes the argument evaluation, conversions,
    method dispatch and exception checks on one shared heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ReflectAbrupt.AbruptFlow
open Objects
open Objects.Reflection (Action Method)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def command : Statement → Code Unit
  | .declare x spec => declare x spec
  | .accessor x k s => accessor x k s
  | .check e m xs => assertion e m xs

theorem command_effect (c h) : effect (command c) h = (step h c).map receipt := by
  cases c with
  | declare => exact declared ..
  | accessor => exact accessor_effect ..
  | check => exact assert_effect ..

def Executed (s : Store) (p : List Statement) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command p) s)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {s p t} : Executed s p t ↔ Steps s p t :=
  (Flow.Linear.Commands.series_trace (walk := run) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) p).trans run_iff

theorem join {s xs ys t} :
    Executed s (xs ++ ys) t ↔ ∃ m, Executed s xs m ∧ Executed m ys t :=
  Flow.Series.trace_append

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p ∧
    (!helper && p.any observation) = true ∧ Executed fresh p h

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ReflectAbrupt.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,h,lex,safe,parsed,seen,ran⟩
    exact ⟨ts,p,lex,safe,parsed,seen,h,executed_iff.mp ran⟩
  · rintro ⟨ts,p,lex,safe,parsed,seen,h,ran⟩
    exact ⟨ts,p,h,lex,safe,parsed,seen,executed_iff.mpr ran⟩

end JsProof.Test262.ReflectAbrupt.AbruptFlow
