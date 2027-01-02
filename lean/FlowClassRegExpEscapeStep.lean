import FlowClassRegExpEscapeValue

/-! Evaluate RegExp.escape before the expected operand. A declaration
    writes its binding only after a successful initialization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscape.EscapeFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open RegExpMatch.AccessFlow (path path_effect resolves)

def normal (s : Text) : Code W Text :=
  (Flow.PatternEscape.escapeString s).bind fun
  | .normal out => .done out
  | _ => .blocked "expected a successful RegExp.escape"

theorem normal_iff {s out} {w t : W} :
    Runs machine (normal s) w out t ↔ Escaped s out ∧ t = w := by
  constructor
  · intro ran
    obtain ⟨c,u,first,next⟩ := Runs.bind_iff.mp ran
    cases c with
    | normal v =>
      cases next
      obtain ⟨valid,rfl⟩ := Flow.PatternEscape.returned.mp first
      exact ⟨⟨installed.escape,Objects.RegExpEscape.invoke_iff.mpr ⟨valid,rfl⟩,valid⟩,rfl⟩
    | _ => cases next
  exact fun ⟨ok,eq⟩ => .bind (Flow.PatternEscape.returned.mpr ⟨ok.2.2,eq⟩) .done

def bindName (name : String) (x : Term) : Code Env Unit :=
  .read fun e => if lookup name e = none then
    (term x).bind fun s => .read fun current => .write ((name,s)::current) (.done ())
  else .blocked "duplicate local"

def row : Stmt → Code Env Unit
  | .bind n x => bindName n x
  | .same a b => (methodReads escapeRefs).bind fun _ =>
    (term a).bind fun s => (normal s).bind fun out =>
    (term b).bind fun expected => expectTrue (decide (out = expected))

theorem row_iff {x e t} : Runs machine (row x) e () t ↔ Stepped e x t := by
  constructor
  · intro ran
    cases x with
    | bind n a =>
      rw [row,bindName,Runs.read_iff] at ran
      by_cases ok : lookup n e = none
      · rw [ite_eq_left ok] at ran
        obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp ran
        obtain ⟨g,rfl⟩ := term_iff.mp first
        cases Runs.write_iff.mp (Runs.read_iff.mp last)
        exact .bind ok g
      rw [ite_eq_right ok] at ran
      cases ran
    | same a b =>
      obtain ⟨_,_,method,r1⟩ := Runs.bind_iff.mp ran
      obtain ⟨_,rfl⟩ := method_iff.mp method
      obtain ⟨_,_,first,r2⟩ := Runs.bind_iff.mp r1
      obtain ⟨input,rfl⟩ := term_iff.mp first
      obtain ⟨_,_,invoked,r3⟩ := Runs.bind_iff.mp r2
      obtain ⟨out,rfl⟩ := normal_iff.mp invoked
      obtain ⟨_,_,second,last⟩ := Runs.bind_iff.mp r3
      obtain ⟨wanted,rfl⟩ := term_iff.mp second
      obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp last
      cases of_decide_eq_true yes
      exact .same input out wanted
  intro step
  cases step with
  | bind ok g =>
    rw [row,bindName,Runs.read_iff,ite_eq_left ok]
    exact .bind (term_iff.mpr ⟨g,rfl⟩) (Runs.read_iff.mpr (Runs.write_iff.mpr .done))
  | same a call b =>
    exact .bind (method_iff.mpr ⟨call.1,rfl⟩) (.bind (term_iff.mpr ⟨a,rfl⟩)
      (.bind (normal_iff.mpr ⟨call,rfl⟩) (.bind (term_iff.mpr ⟨b,rfl⟩)
        ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))))

end JsProof.Test262.RegExpEscape.EscapeFlow
