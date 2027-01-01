import FlowAssignExprAccessObserve

/-!
Complete access scripts execute errors in order and may then perform
another assignment pair. The same source parser, strict mode and trial
list characterize exactly the VM executions from the original realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.CompoundAccessComposition
open Values Objects CompoundAccess
open GeneratorMeta (V flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions)
open Flow (Runs)
open Flow.ObjectEffect (normal inspect require prepare lift next)
open ObjectBox (World State)
variable {strict : Bool} {h t : World} {v : V} {r : Objects.Completion V}

variable {p : CompoundAccess.Program}

def scriptPlan (strict : Bool) : CompoundAccess.Program → Code Unit
  | .errors trials none => attempts strict trials
  | .errors trials (some part) => (attempts strict trials).bind fun _ => repeated strict part
  | .conversion trial => conversion strict trial

def File (strict : Bool) (p : CompoundAccess.Program) (t : World) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (scriptPlan strict p) initial)
    (Flow.VM.start (.done ()) t)

theorem file_iff : File strict p t ↔ Passed strict p t := by
  rw [File,Flow.VM.execution_iff]
  constructor
  · intro ran
    cases p with
    | conversion => exact .conversion (conversion_iff.mp ran)
    | errors trials part =>
      cases part with
      | none => exact .errors (attempts_iff.mp ran)
      | some =>
        obtain ⟨⟨⟩,_,errors,again⟩ := Runs.bind_iff.mp ran
        exact .repeated (attempts_iff.mp errors) (repeated_iff.mp again)
  · intro passed
    cases passed with
    | errors first => exact attempts_iff.mpr first
    | repeated first second =>
      exact Runs.bind_iff.mpr ⟨(),_,attempts_iff.mpr first,repeated_iff.mpr second⟩
    | conversion hit => exact conversion_iff.mpr hit

theorem final_iff : File strict p t ↔ p.run strict = some t :=
  file_iff.trans CompoundAccess.run_iff.symm

theorem check_iff : p.check strict = true ↔ ∃ h, File strict p h :=
  CompoundAccess.check_iff.trans (exists_congr fun _ => file_iff.symm)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p h

theorem pass_iff {effective : String} :
    Pass strict effective ↔ CompoundAccess.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : CompoundAccess.Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) :=
  pass_iff.mpr (CompoundAccess.pass bind comment lex read checked)

theorem passBoth {src header body : String} {ts : Tokens} {p : CompoundAccess.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (CompoundAccess.passBoth bind comment lex read checked mode)

end JsProof.Test262.CompoundAccessComposition
