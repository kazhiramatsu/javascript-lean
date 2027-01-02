import JModelFiles
import FlowKeyedConstructorFile
import FlowKeyedAdderFile
import FlowKeyedLikeFile
import FlowClassStringUnitsFile
import FlowClassRegExpTwiceFile
import FlowClassRegExpBorrowFile
import FlowClassRegExpGuardFile
import FlowTypedStaticValuesFile
import FlowTypedStaticMapFile

/-!
Keyed construction, successful mapping, code unit reads and regular
expression operations retain the final observations of each program.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem reg_exp_compare :
    RegExpCompare.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCompare.parse mode src
        RegExpCompare.TwiceFlow.Complete := by
  rw [← RegExpCompare.TwiceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_borrow :
    RegExpBorrow.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpBorrow.parse mode src
        RegExpBorrow.BorrowFlow.Complete := by
  rw [← RegExpBorrow.BorrowFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_guard :
    RegExpGuard.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpGuardScan.lexCut a b) RegExpGuard.parse mode src
        RegExpGuard.GuardFlow.Complete := by
  rw [← RegExpGuard.GuardFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem keyed_constructor {helpers} :
    KeyedConstructor.Pass helpers mode src ↔
      Accepted sys s KeyedConstructor.lexAll KeyedConstructor.parse mode src
        (KeyedConstructorComposition.File helpers) := by
  rw [accepted_iff, ← KeyedConstructorComposition.pass_iff]
  rfl

theorem keyed_adder {helpers} :
    KeyedAdder.Pass helpers mode src ↔
      Accepted sys s KeyedAdder.lexAll KeyedAdder.parse mode src
        (KeyedAdderComposition.File helpers) := by
  rw [accepted_iff, ← KeyedAdderComposition.pass_iff]
  rfl

theorem keyed_like {helpers} :
    KeyedLike.Pass helpers mode src ↔
      Accepted sys s KeyedLike.lexAll KeyedLike.parse mode src
        (KeyedLikeComposition.File helpers) := by
  rw [accepted_iff, ← KeyedLikeComposition.pass_iff]
  rfl

theorem string_units :
    StringUnits.Pass mode src ↔
      Accepted sys s StringUnits.lex StringUnits.parse mode src
        StringUnits.UnitFlow.Accepted := by
  rw [accepted_iff, ← StringUnits.UnitFlow.pass_iff]
  rfl

theorem typed_static_values :
    TypedStaticValues.Pass mode src ↔
      Accepted sys s TypedStaticValues.lexAll TypedStaticValues.parse mode src
        TypedStaticValuesComposition.Checked := by
  rw [accepted_iff, ← TypedStaticValuesComposition.pass_iff]
  rfl

theorem typed_static_map :
    TypedStaticMap.Pass mode src ↔
      Accepted sys s TypedStaticMap.lexAll TypedStaticMap.parse mode src
        (fun p => TypedStaticMapComposition.Checked p mode) := by
  rw [accepted_iff, ← TypedStaticMapComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
