import FlowTypedArrayConstructorPath
import FlowLinearPrefix
import FlowConstructorCheckNew

/-! The method is selected on the initialized store. The VM then
evaluates each argument and reaches the constructibility gate after
the last fresh identity has been assigned. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConstructorComposition
open TypedArrayConstructors
open TypedArrayBrands (Entry Store)
open ConstructorCheck (Code system Trace trace_iff expect expect_iff)
open Flow (Runs)
variable {p : TypedArrayConstructors.Program} {e : Entry} {n m : Nat}
  {member : TypedArrayConstructors.Member} {seed : Option Seed}
open Flow.Linear (machine require require_iff isolate)
open TypedArrayBrandComposition (typed typed_eq)
open Objects (Calls Heap)
variable {call : Calls Unit} {h t : Store}
open ConstructorCheck (gate gate_iff)
variable {out : ConstructorCheck.Result}

def attempt (p : TypedArrayConstructors.Program) (receiver : Entry × Store) : Code ConstructorCheck.Result :=
  (arguments p.args).bind fun actual =>
    (expect (decide (receiver.2.constructible (.object receiver.1.id) = false))).bind fun _ =>
      gate (.method receiver.1.method) actual

theorem attempt_iff :
    Runs system (attempt p (e,h)) n out m ↔
    (∃ actual, Evaluated n p.args actual m) ∧ h.constructible (.object e.id) = false ∧
    ¬ Constructors.Constructible (.method e.method) ∧ out = .typeError := by
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨args,_,ran,last⟩
    obtain ⟨⟨⟩,_,checked,rejected⟩ := Runs.bind_iff.mp last
    obtain ⟨absent,rfl⟩ := expect_iff.mp checked
    obtain ⟨bad,result,rfl⟩ := gate_iff.mp rejected
    exact ⟨⟨args,arguments_iff.mp ran⟩,of_decide_eq_true absent,bad,result⟩
  · rintro ⟨⟨args,steps⟩,absent,bad,rfl⟩
    exact ⟨args,m,arguments_iff.mpr steps,Runs.bind
      (expect_iff.mpr ⟨decide_eq_true absent,rfl⟩) (gate_iff.mpr ⟨bad,rfl,rfl⟩)⟩

abbrev expand := Flow.LinearPrefix.expansion (L := Store) ConstructorCheck.expansion
abbrev vm := Flow.plain expand

def construct (call : Calls Unit) (p : TypedArrayConstructors.Program) :=
  Flow.LinearPrefix.compile (target call p) (attempt p)

theorem construct_iff :
    Runs vm (construct call p) ({},n) ((e,h),out) (t,m) ↔
      EvaluateNew p e n out m ∧ h = p.initial ∧ t = p.initial := by
  rw [construct,Flow.LinearPrefix.runs_iff,target_iff,attempt_iff]
  constructor
  · rintro ⟨⟨found,init,rfl,rfl⟩,⟨_,args⟩,absent,bad,rfl⟩
    exact ⟨.reject found init args absent bad,rfl,rfl⟩
  · rintro ⟨ran,rfl,rfl⟩
    cases ran with
    | reject found init args absent bad =>
      exact ⟨⟨found,init,rfl,rfl⟩,⟨_,args⟩,absent,bad,rfl⟩

def New (call : Calls Unit) (p : TypedArrayConstructors.Program) (e : Entry)
    (n : Nat) (out : ConstructorCheck.Result) (m : Nat) :=
  Flow.VM.Trace expand (Flow.VM.start (construct call p) ({},n))
    (Flow.VM.start (.done ((e,p.initial),out)) (p.initial,m))

theorem new_iff : New call p e n out m ↔ EvaluateNew p e n out m :=
  Flow.VM.execution_iff.trans
    (construct_iff.trans ⟨And.left,fun ran => ⟨ran,rfl,rfl⟩⟩)

theorem rejects (ran : New call p e n out m) :
    out = .typeError ∧ m = (evaluate n p.args).2 ∧ n ≤ m ∧
      (evaluate n p.args).1.length = p.args.length :=
  (new_iff.mp ran).result

end JsProof.Test262.TypedArrayConstructorComposition
