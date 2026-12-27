import Test262PrimitiveHome
import Test262IntrinsicTypeSites

/-! ECMA-262 (2025) §6.1.5.1, Table 1. Identity zero agrees with
PrimitiveHome. The other well-known symbols are also shared by all
realms. No key is taken from the file name or its metadata. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Symbols
open Objects

inductive Constant where
  | toStringTag | asyncIterator | hasInstance | isConcatSpreadable | iterator | matching
  | matchAll | replace | search | species | split | toPrimitive | unscopables
  deriving Repr, DecidableEq, Lean.ToExpr

def Constant.name : Constant → String
  | .toStringTag => "toStringTag"
  | .asyncIterator => "asyncIterator"
  | .hasInstance => "hasInstance"
  | .isConcatSpreadable => "isConcatSpreadable"
  | .iterator => "iterator"
  | .matching => "match"
  | .matchAll => "matchAll"
  | .replace => "replace"
  | .search => "search"
  | .species => "species"
  | .split => "split"
  | .toPrimitive => "toPrimitive"
  | .unscopables => "unscopables"

def Constant.id : Constant → SymbolId
  | .toStringTag => 0
  | .asyncIterator => 1
  | .hasInstance => 2
  | .isConcatSpreadable => 3
  | .iterator => 4
  | .matching => 5
  | .matchAll => 6
  | .replace => 7
  | .search => 8
  | .species => 9
  | .split => 10
  | .toPrimitive => 11
  | .unscopables => 12

def decode : SymbolId → Option Constant
  | 0 => some .toStringTag
  | 1 => some .asyncIterator
  | 2 => some .hasInstance
  | 3 => some .isConcatSpreadable
  | 4 => some .iterator
  | 5 => some .matching
  | 6 => some .matchAll
  | 7 => some .replace
  | 8 => some .search
  | 9 => some .species
  | 10 => some .split
  | 11 => some .toPrimitive
  | 12 => some .unscopables
  | _ => none

def lookup : String → Option Constant
  | "toStringTag" => some .toStringTag
  | "asyncIterator" => some .asyncIterator
  | "hasInstance" => some .hasInstance
  | "isConcatSpreadable" => some .isConcatSpreadable
  | "iterator" => some .iterator
  | "match" => some .matching
  | "matchAll" => some .matchAll
  | "replace" => some .replace
  | "search" => some .search
  | "species" => some .species
  | "split" => some .split
  | "toPrimitive" => some .toPrimitive
  | "unscopables" => some .unscopables
  | _ => none

def constants : List Constant :=
  [.toStringTag,.asyncIterator,.hasInstance,.isConcatSpreadable,.iterator,.matching,
   .matchAll,.replace,.search,.species,.split,.toPrimitive,.unscopables]

def firstFree : SymbolId := constants.length

theorem below (w : Constant) : w.id < firstFree := by cases w <;> decide

theorem registered (w : Constant) :
    IntrinsicType.wellKnown w.name = true ∧ lookup w.name = some w := by
  cases w <;> exact ⟨rfl,rfl⟩

private theorem listed (xs : List Constant) (name : String)
    (ok : (xs.map Constant.name).contains name = true) : ∃ w : Constant, w.name = name := by
  induction xs with
  | nil => cases ok
  | cons w xs ih =>
    rw [List.map_cons,List.contains_cons,Bool.or_eq_true] at ok
    cases ok with
    | inl yes => exact ⟨w,Eq.symm (of_decide_eq_true yes)⟩
    | inr rest => exact ih rest

theorem catalog (name : String) :
    IntrinsicType.wellKnown name = true ↔ ∃ w : Constant, w.name = name := by
  refine ⟨fun ok => ?_,?_⟩
  · exact listed [.asyncIterator,.hasInstance,.isConcatSpreadable,.iterator,.matching,.matchAll,
      .replace,.search,.species,.split,.toPrimitive,.toStringTag,.unscopables] name ok
  · rintro ⟨w,rfl⟩;exact (registered w).1

theorem decoded (w : Constant) : decode w.id = some w := by cases w <;> rfl

theorem constant_identity {a b : Constant} : a.id = b.id ↔ a = b := by
  refine ⟨fun same => ?_,fun same => congrArg Constant.id same⟩
  have tag := congrArg decode same
  rw [decoded,decoded] at tag;exact Option.some.inj tag

theorem constant_name {a b : Constant} : a.name = b.name ↔ a = b := by
  refine ⟨fun same => ?_,fun same => congrArg Constant.name same⟩
  have name := congrArg lookup same
  rw [(registered a).2,(registered b).2] at name;exact Option.some.inj name

theorem fresh_distinct (w : Constant) (next : SymbolId) (fresh : firstFree ≤ next) :
    w.id ≠ next := Nat.ne_of_lt (Nat.lt_of_lt_of_le (below w) fresh)

end JsProof.Test262.Symbols
