import Test262IntlListRenderLocale
import Test262IntlIterableCounter
import Test262SymbolIdentity

/-!
For postincrement, this.i is updated by Number::add, but the key is obtained by rendering the old Number. Both are exact on all indices used in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open Intl.StringList (Items)
open Intl.StringList.User (text)
open IntlIterable (incremented)
set_option maxHeartbeats 650000
set_option exponentiation.threshold 4096

def sym := Symbols.Constant.iterator.id

def Postfix (n : Nat) :=
  Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1)) ∧
  ∃ s, NumberText.render (.ofNat n) = some s ∧ Assign.indexKey n = .string s

theorem post (n : Nat) (small : n < 8) : Postfix n := by
  refine ⟨(incremented small).next,IntlIterable.digit n,?_,?_⟩
  · cases n with
    | zero => kernel_rfl
    | succ n => exact (incremented (Nat.lt_trans (Nat.lt_succ_self n) small)).rendered
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | k + 8 => exact (Nat.not_lt_of_ge (Nat.le_add_left 8 k) small).elim

structure Transformed (xs : Items) : Prop where
  builtin : Intl.StringList.Builtin.Consumed sym (xs.map text)
  custom : ∃ u, Intl.StringList.User.Full Postfix sym xs u

theorem transformed {xs : Items} (small : xs.length ≤ 8) : Transformed xs := by
  refine ⟨Intl.StringList.Builtin.consumed _ _ ?_,Intl.StringList.User.completeRun _ post small⟩
  rw [List.length_map]
  exact Nat.le_trans small (by decide)

def wellFormed (s : Text) := s.all (fun u => decide (u < 65536)) && decide (s.length ≤ 9007199254740991)

theorem represented {s} (ok : wellFormed s = true) : Text.Representable s := by
  rw [wellFormed,Bool.and_eq_true,Values.checked_all,decide_eq_true_eq] at ok
  exact ⟨fun _ h => of_decide_eq_true (ok.1 _ h),ok.2⟩

structure StringInput (s : Text) : Prop where
  opened : ∀ (ops : Strings.Ops Unit) (h : Heap Unit),
    Strings.Iteration.Creates ops h (text s) (.normal (.ready s),h)
  points : Strings.Iteration.Drains (.ready s) (Strings.Iteration.split s)
  retained : (Strings.Iteration.split s).flatten = s

theorem issued {s : Text} (good : wellFormed s = true) : StringInput s :=
  ⟨Strings.Iteration.string_input (represented good),Strings.Iteration.drains s,Strings.Iteration.roundtrip s⟩

end JsProof.Test262.IntlListRender
