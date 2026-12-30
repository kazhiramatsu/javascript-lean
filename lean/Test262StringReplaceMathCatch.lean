import Test262StringReplaceMathRender
import Test262ThrowValueControl
import Test262Assert

/-! Distinguish an assertion failure from a catchable host exception
before the assignment. Exiting the try statement normally distinguishes
neither path. A fatal resource failure is outside this semantics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open RegExpCore (last)
open RegExpReplace (Replaced Current)
open StringBraced (text)

structure Searches (s : Text) (n : Nat) : Prop where
  firstAttempt : matcher.Selected s .posZero (some (hit n))
  afterFirst : last (some (hit n)) = n
  retry : matcher.Selected s (.ofNat n) none

structure Calculation (src tpl out : Text) (n : Nat) : Prop where
  leftShift : shift 20 = some (.ofNat n)
  rightShift : shift 16 = some (.ofNat 65536)
  input : Puffed [49] n 20 src
  replacement : Puffed [36,49] 65536 15 tpl
  syntaxTree : RegExpSyntax.literal "/(.+)/g" = some ⟨matcher,[103]⟩
  searches : Searches src n
  reset : last none = 0
  array : (hit n).values 1 = [some (text src),some (text src)]
  expansion : ∀ {S : Type} (ops : RegExpExec.Ops S) (box : RegExpReplace.Boxer S) (h : Heap S),
    Replaced ops box src (material (hit n)) h (.template tpl) (.normal out,h)
  finalText : ((Current.mk 0 []).insert src (material (hit n)) out).result src =
    out
  length : out.length = 2^35
  fits : Text.Representable out

theorem nonempty (n : Nat) (positive : 0 < n) :
    matcher.Selected (ones n) .posZero (some (hit n)) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ positive)
  | succ n => exact first n

theorem final_value (n : Nat) (y : Text) :
    ((Current.mk 0 []).insert (ones n) (material (hit n)) y).result (ones n) = y := by
  rw [(result n).2]
  exact inserted _ _

theorem searched (n : Nat) (positive : 0 < n)
    (precise : ArraySearch.truncate (.ofNat n) = .natural n)
    (small : n ≤ ArraySearch.limit) : Searches (ones n) n :=
  ⟨nonempty n positive,last_index n,second n precise small⟩

theorem calculated : Calculation (ones (2^20)) template output (2^20) :=
  ⟨shifted.1,shifted.2,subject_ready,template_ready,parsed,searched (2^20) (by decide) rfl (by decide),rfl,(result _).1,fun ops box h => (replacement_value ops box h).1,
    final_value _ _,exact_length,legal_length⟩

def actual (s : Text) := Datum.number (.ofNat s.length)
def expected (engine : Engine) := Datum.number (engine (.ofNat 2) (.ofNat 36))

theorem distinct (exact : ExactAt engine 2 36) :
    Inputs 2 36 ∧ Harness.same (actual output) (expected engine) = false ∧
    ¬Harness.Returns (some true) (actual output) (expected engine) := by
  have different : Harness.same (actual output) (expected engine) = false := by
    rw [actual,expected,exact,exact_length]
    rfl
  refine ⟨⟨rfl,rfl,rfl⟩,different,?_⟩
  intro returned
  cases returned with
  | sameValue yes => rw [different] at yes; cases yes

inductive Payload where
  | undef
  | test262Error
  | prior (error : Objects.Value)

structure Seen where
  assigned : Option Text := none
  compared : Option Bool := none

abbrev Statement := TryFlow.Action Seen Payload

def attempt (engine : Engine) (y : Except Objects.Value Text) : Statement :=
  fun original => match y with
  | .error e => some (.thrown (.prior e),original)
  | .ok s =>
    let yes := Harness.same (actual s) (expected engine)
    some (if yes then .normal (some .undef) else .thrown .test262Error,⟨some s,some yes⟩)

def emptyCatch : TryFlow.Handler Seen Payload := fun _ h => some (.normal none,h)

def Handled (engine : Engine) (y : Except Objects.Value Text) (error : Payload) (t : Seen) :=
  attempt engine y {} = some (.thrown error,t) ∧
  TryFlow.Execution .undef (attempt engine y) (some emptyCatch) none {}
    (.normal (some .undef),t)

theorem caught {engine : Engine}
    (raised : attempt engine y {} = some (.thrown error,t)) : Handled engine y error t := by
  refine ⟨raised,TryFlow.run_iff.mp ?_⟩
  rw [TryFlow.run,raised]
  rfl

theorem assertion_caught (exact : ExactAt engine 2 36) :
    Handled engine (.ok output) .test262Error ⟨some output,some false⟩ := by
  apply caught
  rw [attempt,(distinct exact).2.1]
  rfl

theorem before_assignment (engine : Engine) (e : Objects.Value) :
    Handled engine (.error e) (.prior e) {} :=
  caught rfl

end JsProof.Test262.StringReplaceMath
