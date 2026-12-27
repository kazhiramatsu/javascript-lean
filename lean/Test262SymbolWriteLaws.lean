import Test262SymbolMethod

/-! PutValue on a primitive base. ToObject supplies the lookup target,
but the receiver of [[Set]] is the original primitive. Even an inherited
writable data entry cannot be installed on a primitive. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolWrite
open Objects SymbolPrototype
open Values (Datum)

theorem denied (call : Calls Slots) (i : SymbolId) (m : Member) (x : Objects.Value) :
    Objects.Set call (withBox i) wrapperId m.key x (.symbol i) 2 (.normal false,withBox i) := by
  refine ⟨_,inherited i m,?_⟩
  cases m with
  | description => exact .missing
  | toPrimitive => exact .readonly
  | toString | valueOf => exact .data .symbol

theorem strict_assignment (call : Calls Slots) (i : SymbolId) (m : Member) (x : Objects.Value) :
    strictSet call (withBox i) wrapperId m.key x (.symbol i) 2 = some (.typeError,withBox i) := by
  rw [strictSet,set_iff.mp (denied call i m x)];rfl

def assignment (strict : Bool) (call : Calls Slots) (i : SymbolId) (m : Member) (x : Objects.Value) :=
  if strict then strictSet call (withBox i) wrapperId m.key x (.symbol i) 2
  else (Objects.set call (withBox i) wrapperId m.key x (.symbol i) 2).map (Outcome.map fun _ => x)

def completion (strict : Bool) (x : Objects.Value) : Objects.Completion Objects.Value :=
  if strict then .typeError else .normal x

theorem keeps_object (strict : Bool) (call : Calls Slots) (i : SymbolId)
    (m : Member) (x : Objects.Value) :
    assignment strict call i m x = some (completion strict x,withBox i) := by
  cases strict with
  | false =>
    rw [assignment,ite_eq_right (by decide),set_iff.mp (denied call i m x)];rfl
  | true => exact strict_assignment call i m x

theorem still_inherited (strict : Bool) (call : Calls Slots) (i : SymbolId)
    (m : Member) (x : Objects.Value) (done : assignment strict call i m x = some (out,t))
    (other : m ≠ .description) :
    Get call t wrapperId m.key (.symbol i) 2 (.normal (.object m.id),t) := by
  rw [keeps_object] at done
  cases done
  exact method_read _ _ other _ _

-- A boxed receiver has a distinct effect. The two writable methods
-- can be shadowed by a new own property on the extensible wrapper.
theorem object_receiver (call : Calls Slots) (i : SymbolId) (m : Member)
    (writable : m = .valueOf ∨ m = .toString) (x : Objects.Value) :
    ∃ t, Objects.Set call (withBox i) wrapperId m.key x (.object wrapperId) 2 (.normal true,t) ∧
      Get call t wrapperId m.key (.object wrapperId) 1 (.normal x,t) := by
  have node : (withBox i).node wrapperId = some wrapper := rfl
  refine ⟨(withBox i).setNode wrapperId (wrapper.put m.key (.fresh x)),?_,?_⟩
  · refine ⟨_,inherited i m,?_⟩
    rcases writable with rfl | rfl <;> exact .data (.create node rfl rfl)
  · exact ⟨_,.own (Heap.node_setNode node _) (Object.own_put _ _ _),.data⟩

inductive Expect where
  | ignore
  | caught
  | same (value : Datum)
  deriving Repr, Lean.ToExpr

def Expect.check (strict : Bool) (rhs : Datum) : Expect → Bool
  | .ignore => !strict
  | .caught => strict
  | .same v => !strict && Harness.same rhs v

def Expect.Satisfied (rhs : Datum) (out : Objects.Completion Objects.Value) : Expect → Prop
  | .ignore => out = .normal (.primitive rhs)
  | .caught => out = .typeError
  | .same v => out = .normal (.primitive v)

theorem expects (mode : Expect) (ok : mode.check strict rhs = true) :
    mode.Satisfied rhs (completion strict (.primitive rhs)) := by
  cases mode with
  | ignore => cases strict <;> first | rfl | cases ok
  | caught => cases strict <;> first | rfl | cases ok
  | same v =>
    rw [Expect.check,Bool.and_eq_true,Bool.not_eq_true',Harness.same_iff] at ok
    rw [ok.1,ok.2];rfl

end JsProof.Test262.SymbolWrite
