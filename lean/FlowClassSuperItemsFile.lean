import FlowClassSuperItems
import Test262Super

/-! The same argument state is visible both to the final assertion
    checks and to the full constructor trace for every fresh identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SuperScripts.ItemsFlow
open SpreadScripts (State Slot Setup Goal Cursor Test)
open Flow.Linear (Cell effect sequence)
open Flow.Constructor (Command Models Parent)

variable {env : Setup} {xs : List Slot} {goal : Goal}

def Execution (env : Setup) (xs : List Slot) (goal : Goal) : Prop :=
  ∃ final, SpreadScripts.SpreadFlow.Execution ⟨env,.construct,xs,goal⟩ final ∧
    ∀ n, Invocation env xs goal n (itemResult goal final n)

theorem execution_iff : Execution env xs goal ↔ ItemsPass env xs goal := by
  constructor
  · rintro ⟨final,ran,full⟩
    obtain ⟨slots,bound,seen⟩ := SpreadScripts.SpreadFlow.execution_iff.mp ran
    exact ⟨final,slots,bound,seen,fun n => invocation_iff.mp (full n)⟩
  · rintro ⟨final,slots,bound,seen,full⟩
    exact ⟨final,SpreadScripts.SpreadFlow.execution_iff.mpr ⟨slots,bound,seen⟩,
      fun n => invocation_iff.mpr (full n)⟩

theorem no_parent {e} (ok : Execution env xs (.raises e)) (n : Nat) :
    ∃ final : State, final.failure = some e ∧
      Invocation env xs (.raises e) n
        (.stopped .arguments (.argument e),SuperCall.start {state := final}) := by
  obtain ⟨final,ran,full⟩ := ok
  exact ⟨final,(SpreadScripts.SpreadFlow.execution_iff.mp ran).2.2.1,full n⟩

theorem bound_once {body bump expected} (ok : Execution env xs (.returns body bump expected))
    (n : Nat) : ∃ final : State, final.failure = none ∧
      Invocation env xs (.returns body bump expected) n
        (.normal ⟨.child,n⟩,⟨⟨final,expected⟩,1,some ⟨.child,n⟩,true⟩) := by
  obtain ⟨final,ran,full⟩ := ok
  exact ⟨final,(SpreadScripts.SpreadFlow.execution_iff.mp ran).2.2.1,full n⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts env xs goal, LexedWith (lexAll .items) strict src ts ∧
    parse .items ts = some [.items env xs goal] ∧ Execution env xs goal

theorem pass_iff {strict src} : Pass strict src ↔ SuperScripts.Pass .items strict src := by
  constructor
  · rintro ⟨_,env,xs,goal,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,(by intro h; cases h),execution_iff.mp ran⟩
  · rintro ⟨_,ss,lexed,parsed,_,ok⟩
    match ss with
    | [.items env xs goal] => exact ⟨_,env,xs,goal,lexed,parsed,execution_iff.mpr ok⟩
    | [.record ..] | [] | _::_::_ => cases ok

end JsProof.Test262.SuperScripts.ItemsFlow
