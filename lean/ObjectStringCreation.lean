import ObjectStringConversion

/-! ECMA-262 (2025) §22.1.1.1. The argument list can be empty
or supply a value with its symbol description, if any. A direct
String call has the SymbolDescriptiveString special case. Invoking
the constructor always goes through ToString on a present value. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Creation
open Values (Text)
variable {S : Type}

inductive Input where
  | missing
  | supplied (v : Value) (description : Option Text)
  deriving Lean.ToExpr

def descriptive (d : Option Text) := [83,121,109,98,111,108,40] ++ d.getD [] ++ [41]

def describe (d : Option Text) (h : Heap S) : Option (Outcome S Text) :=
  if allowed (descriptive d) then some (.normal (descriptive d),h) else none

def convert (ops : Ops S) (h : Heap S) (construct : Bool) : Input → Option (Outcome S Text)
  | .missing => some (.normal [],h)
  | .supplied (.symbol i) d => if construct then toText ops h (.symbol i) else describe d h
  | .supplied v _ => toText ops h v

inductive Converted (ops : Ops S) (h : Heap S) : Bool → Input → Outcome S Text → Prop where
  | missing : Converted ops h mode .missing (.normal [],h)
  | symbol : Text.Representable (descriptive description) →
      Converted ops h false (.supplied (.symbol i) description) (.normal (descriptive description),h)
  | string : (mode = true ∨ ∀ i, v ≠ .symbol i) →
      Coerced ops h v .string ops.codec.asText out →
      Converted ops h mode (.supplied v description) out

variable {ops : Ops S} {h : Heap S}

theorem convert_iff :
    convert ops h mode arg = some out ↔ Converted ops h mode arg out := by
  constructor
  · intro ok
    cases arg with
    | missing => cases ok; exact .missing
    | supplied v d =>
      cases v with
      | primitive x => exact .string (.inr (by intro i eq;cases eq)) (coerce_iff.mp ok)
      | object i => exact .string (.inr (by intro j eq;cases eq)) (coerce_iff.mp ok)
      | symbol i =>
        cases mode with
        | true => exact .string (.inl rfl) (coerce_iff.mp ok)
        | false =>
          change describe d h = some out at ok
          rw [describe] at ok
          split at ok
          next yes => cases ok;exact .symbol (allowed_iff.mp yes)
          next => cases ok
  · intro run
    cases run with
    | missing => rfl
    | symbol valid =>
      rw [convert,describe,ite_eq_left (allowed_iff.mpr valid)]
      rfl
    | @string mode v out _ ordinary step =>
      cases v with
      | primitive | object => exact coerce_iff.mpr step
      | symbol i =>
        cases ordinary with
        | inl present => cases present; exact coerce_iff.mpr step
        | inr absent => exact False.elim (absent i rfl)

theorem symbol_split (ops : Ops S) (h : Heap S) (id : SymbolId)
    (ok : Text.Representable (descriptive d)) :
    convert ops h false (.supplied (.symbol id) d) = some (.normal (descriptive d),h) ∧
    convert ops h true (.supplied (.symbol id) d) = some (.typeError,h) :=
  ⟨convert_iff.mpr (.symbol ok),(symbol_errors ops h id).1⟩

theorem missing_vs_undefined (ops : Ops S) (h : Heap S) (mode : Bool) :
    convert ops h mode .missing = some (.normal [],h) ∧
    convert ops h mode (.supplied .undef none) =
      some (.normal [117,110,100,101,102,105,110,101,100],h) := ⟨rfl,rfl⟩

end JsProof.Objects.Strings.Creation
