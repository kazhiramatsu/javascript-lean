import Test262TypedArrayOperations
import Test262AccessorNames

/-! Standalone Script declarations and observations. A named Slot is
a single IdentifierName. Symbols have their own constructors. Getter
selection goes through Object.getOwnPropertyDescriptor, leaving ordinary
receiver access to the evaluator. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands

abbrev Tokens := AccessorScripts.Tokens
abbrev Reader := AccessorScripts.Reader
abbrev lexAll := AccessorScan.lexAll

-- Additional names supplied by the pinned testTypedArray.js helper.
def helperNames : List String :=
  ["TypedArray","floatArrayConstructors","nonClampedIntArrayConstructors",
   "intArrayConstructors","bigIntArrayConstructors","typedArrayConstructors",
   "allTypedArrayConstructors","makePassthrough","makeArray","makeArrayLike",
   "makeIterable","makeArrayBuffer","makeResizableArrayBuffer","makeGrownArrayBuffer",
   "copyIntoArrayBuffer","makeShrunkArrayBuffer","makeImmutableArrayBuffer","typedArrayCtorArgFactories",
   "ctorArgFactoryMatchesSome","testWithAllTypedArrayConstructors",
   "testWithTypedArrayConstructors","testWithBigIntTypedArrayConstructors",
   "nonAtomicsFriendlyTypedArrayConstructors","testWithNonAtomicsFriendlyTypedArrayConstructors",
   "testWithAtomicsFriendlyTypedArrayConstructors","testTypedArrayConversions",
   "isFloatTypedArrayConstructor","floatTypedArrayConstructorPrecision"]

-- In the extensible Script global environment the inherited
-- Object.prototype.toLocaleString is not an own binding. A var creates
-- an own property here (§9.1.1.4.16). No earlier read is allowed.
def bindingName (s : String) : Bool :=
  (Realm.scriptIdentifier s || decide (s = "toLocaleString")) && !helperNames.contains s

theorem protected_binding {s : String} (valid : bindingName s = true) :
    (Realm.scriptNames.contains s = false ∨ s = "toLocaleString") ∧
    helperNames.contains s = false := by
  rw [bindingName,Bool.and_eq_true] at valid
  obtain ⟨ok,fresh⟩ := valid
  constructor
  · cases localOk : Realm.scriptIdentifier s with
    | true => exact .inl (Realm.not_global localOk)
    | false => rw [localOk] at ok;exact .inr (of_decide_eq_true ok)
  · cases hit : helperNames.contains s with
    | false => rfl
    | true => rw [hit] at fresh;cases fresh

inductive Member where
  | named (key : String)
  | species | tag | iterator
  deriving Repr, DecidableEq, Lean.ToExpr

structure Root where
  name : String
  prototype : Bool
  deriving Repr, Lean.ToExpr

structure Ref where
  base : Root
  member : Option Member
  deriving Repr, Lean.ToExpr

inductive Buffer where
  | fresh (bytes : Nat)
  | named (name : String)
  deriving Repr, Lean.ToExpr

inductive Atom where
  | scalar (value : SearchScripts.Scalar)
  | ref (target : Ref)
  | plain | array | symbol | function | concise
  | arrayBuffer (n : Nat)
  | dataView (b : Buffer) (offset length : Nat)
  | int8Array (n : Nat)
  | descriptor (target : Root) (key : Member) (readGetter : Bool)
  deriving Repr, Lean.ToExpr

inductive Dispatch where
  | direct | call | construct
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Probe where
  | read (target : Ref)
  | typeOf (target : Ref)
  | invoke (kind : Dispatch) (target : Ref) (args : List Atom)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (name : String) (initial : Atom)
  | throws (actual : Probe)
  | same (actual : Probe) (expected : Atom)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

end JsProof.Test262.TypedArrayBrands
