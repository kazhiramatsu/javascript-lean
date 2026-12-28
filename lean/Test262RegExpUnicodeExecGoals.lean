import Test262RegExpUnicodeExecText

/-! All capture and cursor assertions use the completed state.
The IsArray branch requires provenance of a successful intrinsic hit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeExec
open Objects
open Values (Datum)
open StringScripts (World)
open RegExpArrayResult (Origin classify)

abbrev Result := Objects.Completion RegExpCore.AnswerId

inductive Goal where
  | array (goal : RegExpItems.Goal)
  | text (entry field : Key) (value : Datum)
  | offset (value : Datum)
  | miss
  | locked
  deriving Lean.ToExpr

def inspect (rx : ObjectId) (h : World) : Result → Goal → Bool
  | .normal (some j),.array g => (h.node j).isSome && RegExpItems.inspect h j g
  | .normal (some j),.text k field d => nested h j k field d
  | .normal _,.offset d => RegExpExecArguments.read h rx RegExpExec.lastKey d
  | .normal none,.miss => true
  | .typeError,.locked => true
  | _,_ => false

inductive Observed (rx : ObjectId) (h : World) : Result → Goal → Prop where
  | array : RegExpItems.Observed h j g → Observed rx h (.normal (some j)) (.array g)
  | text : Nested h j k field d → Observed rx h (.normal (some j)) (.text k field d)
  | offset : RegExpExecArguments.Saw h rx RegExpExec.lastKey d →
      Observed rx h (.normal answer) (.offset d)
  | miss : Observed rx h (.normal none) .miss
  | locked : Observed rx h .typeError .locked

def Allocated (h : World) (result : Result) := ∀ j, result = .normal (some j) → Origin 1 j h

theorem observed (made : Allocated h result) (ok : inspect rx h result g = true) :
    Observed rx h result g := by
  unfold inspect at ok
  split at ok
  next j a =>
    obtain ⟨existsNode,pass⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : h.node j with
    | none => rw [hit] at existsNode;cases existsNode
    | some => exact .array (RegExpItems.observed (classify (made _ rfl) hit) pass)
  next => exact .text (nested_read ok)
  next => exact .offset (RegExpExecArguments.saw ok)
  next => exact .miss
  next => exact .locked
  next => cases ok

theorem every {goals : List Goal} (made : Allocated h result)
    (ok : goals.all (inspect rx h result) = true) : ∀ g ∈ goals, Observed rx h result g := by
  induction goals with
  | nil => intro _ no;cases no
  | cons g more ih =>
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro a member
    cases member with
    | head => exact observed made pass
    | tail _ hit => exact ih rest a hit

end JsProof.Test262.RegExpUnicodeExec
