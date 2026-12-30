import Test262IntlRelativeCoerce

/-!
The common argument pipeline for format and formatToParts is sufficient
to prove every abrupt case. A TypeError on the unit argument takes
precedence even over an already converted non-finite number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Relative (heap rangeProto receiver Steps run raise normalize)
open Intl.Options (ascii)

def seconds : V := .primitive (.text (ascii "second"))
def zero : V := .primitive (.number .posZero)

structure Execution (m : Method) (v u : V) (out : Outcome Unit Intl.Relative.Arguments) : Prop where
  selected : Available m
  ordered : Steps operations rangeProto heap v u out
  result : run operations rangeProto branded heap (.object receiver) v u = some out

theorem executed (m : Method) {v u out} (steps : Steps operations rangeProto heap v u out) :
    Execution m v u out :=
  ⟨available m,steps,by rw [Intl.Relative.argument_entry created.brand]; exact steps.exec⟩

theorem valueSymbol (m : Method) (i : SymbolId) :
    Execution m (.symbol i) seconds (.typeError,heap) :=
  executed m (.typeNumber (symbol_number i))

theorem unitSymbol (m : Method) (v : Number) (i : SymbolId) :
    Execution m (.primitive (.number v)) (.symbol i) (.typeError,heap) :=
  executed m (.typeUnit (Strings.coerce_iff.mp (by rfl)) (symbol_text i))

def nonfinite (v : Input) :=
  match toNumber v with
  | some n => !n.isFinite
  | none => false

def invalid (u : Input) :=
  match toText u with
  | some word => (Intl.Relative.singular word).isNone
  | none => false

structure BadValue (m : Method) (v : Input) : Prop where
  reason : ∃ n, toNumber v = some n ∧ n.isFinite = false
  result : Execution m v.value seconds (raise rangeProto heap)

structure BadUnit (m : Method) (u : Input) : Prop where
  reason : ∃ word, toText u = some word ∧
    Intl.Relative.UnitText operations heap u.value (.normal word,heap) ∧
    ∀ name ∈ Intl.Relative.names, word ≠ name ∧ word ≠ name ++ [115]
  result : Execution m zero u.value (raise rangeProto heap)

theorem badValue (m : Method) {v} (ok : nonfinite v = true) : BadValue m v := by
  cases c : toNumber v with
  | none => rw [nonfinite,c] at ok; cases ok
  | some n =>
    rw [nonfinite,c] at ok
    change (!n.isFinite) = true at ok
    rw [Bool.not_eq_true'] at ok
    have bad := ok
    have unit : Intl.Relative.UnitText operations heap seconds (.normal (ascii "second"),heap) :=
      Strings.coerce_iff.mp (by rfl)
    refine ⟨⟨n,c,bad⟩,executed m ?_⟩
    have step := Steps.converted (p:=rangeProto) (converted c) unit
    rw [Intl.Relative.range_iff.mpr (Or.inl bad)] at step
    exact step

theorem badUnit (m : Method) {u} (ok : invalid u = true) : BadUnit m u := by
  cases c : toText u with
  | none => rw [invalid,c] at ok; cases ok
  | some word =>
    rw [invalid,c] at ok
    change (Intl.Relative.singular word).isNone = true at ok
    have bad : Intl.Relative.singular word = none := by
      cases h : Intl.Relative.singular word with
      | some => rw [h] at ok; cases ok
      | none => rfl
    have num : Intl.Relative.Numeric operations heap zero (.normal .posZero,heap) :=
      Strings.coerce_iff.mp (by rfl)
    refine ⟨⟨word,c,rendered c,Intl.Relative.missed bad⟩,executed m ?_⟩
    have step := Steps.converted (p:=rangeProto) num (rendered c)
    rw [Intl.Relative.range_iff.mpr (Or.inr ⟨rfl,bad⟩)] at step
    exact step

end JsProof.Test262.IntlRelative
