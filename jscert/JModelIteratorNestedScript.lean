import JModelCommandProfiles
import Test262IteratorNested

/-! Nested helper requests replace the heap without changing the actions
or iterator identity chosen at setup. This also holds for handled errors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorNestedScript
open Test262 Commands
open IteratorNested
variable {h z : IteratorNested.State} {xs : List Command} {strict : Bool} {src : String}

theorem single : Implements IteratorNested.run (fun s x t => IteratorNested.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorNested.run h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

def identity (s : IteratorNested.State) := (s.1,s.2.1)

theorem frame {cmd} (hit : IteratorNested.run h cmd = some z) : identity z = identity h := by
  have action := step_iff.mp hit
  cases cmd with
  | request q b =>
    obtain ⟨_,_,_,_,_,rfl⟩ := action
    rfl
  | error name =>
    obtain ⟨_,_,_,_,rfl⟩ := action
    rfl
  | same x k v =>
    obtain ⟨_,rfl⟩ := action
    rfl

theorem caught {xs ys name}
    (path : Trace IteratorNested.run h (xs ++ .error name :: ys) z) :
    ∃ s exit t, Trace IteratorNested.run h xs s ∧
      IteratorBox.Driver.ask s.1 s.2.2 s.2.1 .next = some (exit,t) ∧
      IteratorTrace.found t (some name) exit = true ∧
      Trace IteratorNested.run (s.1,s.2.1,t) ys z := by
  obtain ⟨s,u,before,hit,after⟩ := at_call.mp path
  obtain ⟨exit,t,thrown,observed,rfl⟩ := error_iff.mp hit
  exact ⟨s,exit,t,before,thrown,observed,after⟩

def Script := SetupFile lexAll parse (fun p => setup p.start) IteratorNested.Program.body
  IteratorNested.run identity

theorem file : IteratorNested.Pass strict src ↔ Script strict src :=
  setup_file (rel := Steps) (items := IteratorNested.Program.body)
    (lexer := lexAll) (parser := parse) (init := fun p : IteratorNested.Program => setup p.start)
    frame sequence_iff

end JsProof.JSCert.Registered.IteratorNestedScript
