import FlowConstructorCheckNew
import Test262DirectConstructors

/-!
Direct throw assertions have no isConstructor probe. They also permit
the three prototype objects. For those, inspect the actual construct
slot after evaluating arguments. In particular callability of
Function.prototype is not evidence of constructibility.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DirectConstructorComposition
open DirectConstructors ConstructorCheck
open Values (Number)
open Flow (Runs)

variable {library : DirectConstructors.Library} {now : Number} {s : DirectConstructors.Statement}
  {sys : Flow.System Nat Empty Unit} {n m : Nat} {out : Verdict} {strict : Bool}
  {xs ys : List DirectConstructors.Statement}

def reject (p : Prototype) : Code Verdict :=
  if p.slots.construct then .blocked "unexpected prototype constructor"
  else .done .typeError

def invoke (library : DirectConstructors.Library) (now : Number)
    (s : DirectConstructors.Statement) : Code Verdict :=
  match prototype s.target.names with
  | none =>
    (attempt (library s.target.root) now s.attempt).bind fun _ => .done .typeError
  | some p => (arguments s.args).bind fun _ => reject p

theorem invoke_iff :
    Runs sys (invoke library now s) n out m ↔ Evaluated library now s n out m := by
  rw [invoke]
  cases proto : prototype s.target.names with
  | none =>
    constructor
    · intro run
      obtain ⟨⟨⟩,_,attempted,done⟩ := Runs.bind_iff.mp run
      cases done
      exact .method (attempt_iff.mp attempted)
    · intro ok
      cases ok with
      | method tried => exact Runs.bind (attempt_iff.mpr tried) .done
      | builtin path hit _ _ =>
        cases path
        rw [proto] at hit
        cases hit
  | some p =>
    constructor
    · intro run
      obtain ⟨_,_,args,last⟩ := Runs.bind_iff.mp run
      rw [reject,p.no_construct] at last
      cases last
      exact .builtin .direct proto (ConstructorCheck.arguments_iff.mp args) p.no_construct
    · intro ok
      obtain ⟨thrown,stop⟩ := ok.result
      cases (finish_iff _ _).mp thrown
      subst m
      apply Runs.bind (ConstructorCheck.arguments_iff.mpr (Constructors.evaluate_steps n s.args))
      rw [reject,p.no_construct]
      exact .done

def assertion (library : DirectConstructors.Library) (now : Number)
    (s : DirectConstructors.Statement) : Code Unit :=
  (invoke library now s).bind fun result =>
    expect (decide (finish s.sentinel result = .typeError))

theorem assertion_iff :
    Runs sys (assertion library now s) n () m ↔
      ∃ v, Evaluated library now s n v m ∧ finish s.sentinel v = .typeError := by
  rw [assertion,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,run,test⟩
    obtain ⟨ok,rfl⟩ := expect_iff.mp test
    exact ⟨_,invoke_iff.mp run,of_decide_eq_true ok⟩
  · rintro ⟨_,run,eq⟩
    exact ⟨_,_,invoke_iff.mpr run,expect_iff.mpr ⟨decide_eq_true eq,rfl⟩⟩

theorem sentinel_unreached (run : Trace (assertion library now s) n () m) :
    Trace (invoke library now s) n .typeError m ∧ m = n + allocationCount s.args := by
  obtain ⟨_,ran,eq⟩ := assertion_iff.mp (trace_iff.mp run)
  cases (finish_iff _ _).mp eq
  exact ⟨trace_iff.mpr (invoke_iff.mpr ran),
    ran.result.2.trans (allocations (Constructors.evaluate_steps n s.args))⟩

end JsProof.Test262.DirectConstructorComposition
