import FlowClassSpreadDelivery
import FlowClassOrdinaryBuild

/-! A complete file traces argument collection, the array capacity
    boundary and all applicable checks. The final state includes the
    value prefix, alias bit, every iterator receipt and the exact error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SpreadScripts.SpreadFlow
open Flow (Runs)
open Flow.Linear (Cell machine expansion effect runs_iff sequence)
open JsProof.Spread (End Access)

variable {s t : State} {c : Cursor} {env : Setup}

def validate (stmt : Statement) : Command Unit :=
  .read fun w =>
    Flow.OrdinaryAccess.require (w.1.items.length ≤ 4294967295)
      ((assess stmt.form stmt.goal).bind fun ok =>
        Flow.OrdinaryAccess.require (ok = true) (.done ()))

theorem validation {stmt : Statement} {next} :
    Runs machine (validate stmt) (s,c) () next ↔
    s.items.length ≤ 4294967295 ∧ Observed stmt.form s stmt.goal ∧ (s,c) = next := by
  rw [validate,Runs.read_iff,Flow.OrdinaryAccess.required,Runs.bind_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,_,tested,last⟩
    rw [runs_iff,assessed] at tested
    cases tested
    obtain ⟨ok,last⟩ := Flow.OrdinaryAccess.required.mp last
    cases last
    exact ⟨(observed_iff ..).mp ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,_,runs_iff.mpr (assessed ..),Flow.OrdinaryAccess.required.mpr
      ⟨(observed_iff ..).mpr ok,.done ..⟩⟩

def compile (stmt : Statement) : Command Unit :=
  (slots stmt.setup stmt.slots).bind fun _ => validate stmt

def Execution (stmt : Statement) (final : State) :=
  Flow.VM.Trace expansion (Flow.VM.start (compile stmt) ({},{}))
    (Flow.VM.start (.done ()) (final,{}))

theorem execution_iff {stmt s} : Execution stmt s ↔
    Evaluates stmt.setup {} stmt.slots s ∧ s.items.length ≤ 4294967295 ∧
      Observed stmt.form s stmt.goal := by
  rw [Execution,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,⟨_,_⟩,ran,last⟩
    obtain ⟨bound,seen,eq⟩ := validation.mp last
    cases eq
    exact ⟨slots_iff.mp ran,bound,seen⟩
  · rintro ⟨ran,bound,seen⟩
    exact ⟨(),_,slots_iff.mpr ran,validation.mpr ⟨bound,seen,rfl⟩⟩

theorem execution_unique {stmt} (one : Execution stmt s) (two : Execution stmt t) : s = t :=
  (execution_iff.mp one).1.deterministic (execution_iff.mp two).1

theorem successful {stmt} : (∃ s, Execution stmt s) ↔ Successful stmt :=
  ⟨fun ⟨_,ran⟩ => ⟨_,execution_iff.mp ran⟩,fun ⟨_,ok⟩ => ⟨_,execution_iff.mpr ok⟩⟩

theorem checked_iff {stmt : Statement} : stmt.check = true ↔ ∃ s, Execution stmt s :=
  (successful_iff stmt).trans successful.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts stmt s, LexedWith lexAll strict src ts ∧ parse ts = some [stmt] ∧ Execution stmt s

theorem pass_iff {strict src} : Pass strict src ↔ SpreadScripts.Pass strict src := by
  constructor
  · rintro ⟨_,_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,(by intro no; cases no),_,rfl,successful.mp ⟨_,ran⟩⟩
  · rintro ⟨_,_,lexed,parsed,_,stmt,rfl,done⟩
    obtain ⟨s,ran⟩ := successful.mpr done
    exact ⟨_,stmt,s,lexed,parsed,ran⟩

end JsProof.Test262.SpreadScripts.SpreadFlow
