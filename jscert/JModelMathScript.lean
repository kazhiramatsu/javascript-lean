import JModelMathStatements

/-!
Every relational script has a last observed equality at the final
bindings. A successful executable check also gives a closed machine
trace for this same source, without a completeness claim for all
transcendental branches of the mathematical specification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.MathExpression
open Test262 MathExact
open AsyncMachine (Ends)
variable {s : Scope} {p : MathExact.Program} {src : String} {strict : Bool}

theorem executes (ok : MathExact.run s p = true) : ∃ t, Ends (block p) s () t := by
  induction p generalizing s with
  | nil => cases ok
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases x with
      | set => cases ok
      | expect a b =>
        rw [MathExact.run] at ok
        cases hit : step s (.expect a b) with
        | none => rw [hit] at ok; cases ok
        | some t => exact ⟨t,cons.mpr ⟨t,hit,nil.mpr rfl⟩⟩
    | cons y tail =>
      rw [MathExact.run] at ok
      cases hit : step s x with
      | none => rw [hit] at ok; cases ok
      | some u =>
        rw [hit] at ok
        obtain ⟨t,done⟩ := ih ok
        exact ⟨t,cons.mpr ⟨u,hit,done⟩⟩

def Script := Accepted Flow.Linear.machine ([] : Scope) lexAll parse

def OpenFile (strict : Bool) (src : String) :=
  Script strict src (fun p => ∃ t, Complete [] p t)

theorem file : MathExact.Pass strict src ↔ OpenFile strict src :=
  Series.file (fun _ => steps)

def Checked := ReadProgram.File lexAll parse block [] (fun p _ t => Complete [] p t)

theorem checked {ts}
    (read : LexedWith lexAll strict src ts) (parsed : parse ts = some p)
    (ok : check p = true) : Checked strict src := by
  obtain ⟨t,trace⟩ := executes ok
  obtain ⟨_,finished,_⟩ := steps.mp (verified ok)
  exact ReadProgram.file_iff.mpr ⟨ts,p,read,parsed,(),t,trace,finished,path trace⟩

end JsProof.JSCert.Registered.MathExpression
