import Test262SmStrictSyntaxCompile
import Test262NumberText
import Test262Lex

/-!
PropName drops computed keys. Only two colon definitions whose static string is __proto__ trigger the duplicate error. A decimal or integer property has a non-NaN numeric value, disjoint from that special spelling for every round-tripping numeral.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictProperties
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open Values (Number)
open SmStrictSyntax (Request Probe)


def proto := ascii "__proto__"

theorem notNumeric : NumericText.toNumber proto = some .nan := rfl

theorem disjoint {v : Number} {s} (ok : v ≠ .nan)
    (read : NumericText.toNumber s = some (NumberText.canonical v)) : s ≠ proto := by
  rintro rfl
  have e := Option.some.inj (read.symm.trans notNumeric)
  unfold NumberText.canonical at e
  split at e
  · cases e
  · exact ok e

inductive Key where
  | literal (s : Text)
  | number (m : Nat) (e : Int)
  | computed (s : Text)
  deriving Repr

def Key.bounded : Key → Bool
  | .number m e => Decimal.admitted m e
  | _ => true

def Key.Safe : Key → Prop
  | .number m e => ∃ v, Decimal.ofParts false m e = some v ∧ v ≠ .nan ∧
      (∀ s, NumericText.toNumber s = some (NumberText.canonical v) → s ≠ proto) ∧
      ∀ s, NumberText.render v = some s → s ≠ proto
  | _ => True

theorem bounded_iff {k : Key} : k.bounded = true ↔ k.Safe := by
  cases k with
  | literal | computed => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | number m e =>
    rw [Key.bounded,Decimal.admitted_iff,← Decimal.ofParts_domain false]
    constructor
    · rintro ⟨v,hit⟩
      have notNan := ((Decimal.ofParts_iff ..).mp hit).2.2.not_nan
      exact ⟨v,hit,notNan,fun _ => disjoint notNan,fun _ h => disjoint notNan (NumberText.roundtrip h)⟩
    · rintro ⟨v,h,_⟩;exact ⟨v,h⟩

inductive Definition where
  | data | getter | setter
  deriving Repr

structure Item where
  form : Definition
  name : Key
  deriving Repr

def Item.isProto : Item → Bool
  | ⟨.data,.literal s⟩ => Text.equal s proto
  | _ => false

def special : Item := ⟨.data,.literal proto⟩

theorem special_iff {i : Item} : i.isProto = true ↔ i = special := by
  obtain ⟨form,name⟩ := i
  cases form <;> cases name <;> simp only [Item.isProto,special,Text.equal_iff,
    Item.mk.injEq,Key.literal.injEq,reduceCtorEq, Bool.false_eq_true,true_and,false_and]

def repeated : List Item → Bool
  | [] => false
  | x::xs => x.isProto && xs.any Item.isProto || repeated xs

inductive Duplicate : List Item → Prop where
  | head : special ∈ xs → Duplicate (special::xs)
  | next : Duplicate xs → Duplicate (x::xs)

theorem hasSpecial {xs : List Item} : xs.any Item.isProto = true ↔ special ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | cons x xs ih =>
    rw [List.any_cons,Bool.or_eq_true,ih,special_iff,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem repeated_iff {xs} : repeated xs = true ↔ Duplicate xs := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => nomatch h⟩
  | cons x xs ih =>
    rw [repeated,Bool.or_eq_true,Bool.and_eq_true,special_iff,hasSpecial,ih]
    constructor
    · rintro (⟨rfl,m⟩|d)
      · exact .head m
      · exact .next d
    · intro bad
      cases bad with
      | head m => exact .inl ⟨rfl,m⟩
      | next d => exact .inr d

def safe (xs : List Item) := xs.all (fun i => i.name.bounded)
def Safe (xs : List Item) := ∀ i ∈ xs, i.name.Safe

theorem safe_iff {xs} : safe xs = true ↔ Safe xs := by
  induction xs with
  | nil => exact ⟨fun _ i m => (nomatch m),fun _ => rfl⟩
  | cons i xs ih =>
    change (i.name.bounded && safe xs) = true ↔ _
    rw [Bool.and_eq_true,bounded_iff,ih]
    constructor
    · rintro ⟨h,t⟩ j mem
      cases mem with
      | head => exact h
      | tail _ m => exact t _ m
    · intro ok;exact ⟨ok i (.head _),fun j m => ok j (.tail _ m)⟩

theorem accessor (name : Key) (xs : List Item) :
    repeated (⟨.getter,name⟩::xs) = repeated xs ∧
    repeated (⟨.setter,name⟩::xs) = repeated xs :=
  ⟨rfl,rfl⟩

end JsProof.Test262.SmStrictProperties
