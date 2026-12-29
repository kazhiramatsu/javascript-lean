import Test262NumericTextRules
import Test262AccessorCatalogueAccess
import ObjectStringSeriesUnits
import Test262AnnexPropertyHeap

/-!
ECMA-262 16th edition §22.1.2.1. Resolve the String method and run primitive conversion before the single-code-unit result. A suffix following a hexadecimal or Unicode escape remains a separate unit. Inputs excluded by the primitive conversion or numeric range do not produce a proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnits
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Heap Object Descriptor)
open Objects.Strings.Series (fromCode single addition Sum Singleton)
open AnnexProperty (allowed permit)

open AccessorCatalogue (Family realm firstId callable)

def method := firstId .string

def Available : Prop :=
  AccessorCatalogue.Resolved realm 0 (.field "String" "fromCharCode") (.object method) ∧
  callable method = true ∧
  ∀ call : Objects.Calls Unit, Objects.Get call realm Family.string.global
    (key "fromCharCode") (.object Family.string.global) 4 (.normal (.object method),realm)

theorem available : Available := by
  have own : AccessorCatalogue.Reads realm Family.string.global (key "fromCharCode")
      (.object method) := AccessorCatalogue.data_iff.mp rfl
  exact ⟨AccessorCatalogue.resolve_iff.mp rfl,rfl,fun call => own.unchanged call _⟩

inductive Input where
  | code (n : Nat)
  | text (s : Text)
  deriving Lean.ToExpr

def value (x : Input) : V :=
  match x with
  | .code n => num n
  | .text s => .primitive (.text s)

def call : Input → Option Text
  | .code n => if n < 65536 then some [n] else none
  | .text s => do fromCode (← NumericText.toNumber s)

inductive Invoke : Input → Text → Prop
  | code (lookup : Available) (small : i < 65536) (unit : Singleton i) :
      Invoke (.code i) [i]
  | text (lookup : Available) (cast : NumericText.Converts s n)
      (slot : fromCode n = some result) : Invoke (.text s) result

theorem call_iff : call x = some t ↔ Invoke x t := by
  constructor
  · intro ok
    cases x with
    | code n =>
      rw [call] at ok
      split at ok
      next small => cases ok; exact .code available small (single small)
      next => cases ok
    | text s =>
      obtain ⟨v,cast,slot⟩ := unpack ok
      exact .text available ((NumericText.toNumber_iff _ _).mp cast) slot
  · intro ok
    cases ok with
    | code _ bound _ => rw [call,ite_eq_left bound]
    | text _ cast slot => exact repack ((NumericText.toNumber_iff _ _).mpr cast) slot

theorem Invoke.unit (ok : Invoke x t) : ∃ i, t = [i] ∧ i < 65536 := by
  cases ok with
  | code _ small _ => exact ⟨_,rfl,small⟩
  | @text s n result _ _ slot =>
    cases offset : Objects.ArraySearch.truncate n with
    | natural k =>
      rw [fromCode,offset] at slot
      cases slot
      exact ⟨_,rfl,Nat.mod_lt k (by decide : 0 < 65536)⟩
    | _ => rw [fromCode,offset] at slot; cases slot

theorem Invoke.unique (a : Invoke x s) (b : Invoke x t) : s = t :=
  Option.some.inj ((call_iff.mpr a).symm.trans (call_iff.mpr b))

inductive Expr where
  | literal (s : Text)
  | apply (x : Input) (suffix : Option Text)
  deriving Lean.ToExpr

def append (s : Text) : Option Text → Text
  | none => s
  | some right => s ++ right

def eval : Expr → Option Text
  | .literal s => some s
  | .apply x suffix => do pure (append (← call x) suffix)

inductive Evaluated : Expr → Text → Prop
  | literal : Evaluated (.literal s) s
  | apply : Invoke x t → Evaluated (.apply x suffix) (append t suffix)

theorem eval_iff : eval e = some t ↔ Evaluated e t := by
  constructor
  · intro ok
    cases e with
    | literal => cases ok; exact .literal
    | apply x suffix =>
      obtain ⟨_,ran,ok⟩ := unpack ok
      cases ok
      exact .apply (call_iff.mp ran)
  · intro done
    cases done with
    | literal => rfl
    | apply x => exact repack (call_iff.mpr x) rfl

theorem leading {n : Nat} {suffix : Text} (small : n < 65536) :
    eval (.apply (.code n) (some suffix)) = some (n::suffix) :=
  eval_iff.mpr (.apply (.code available small (single small)))

structure Question where
  lhs : Expr
  rhs : Expr
  message : Text
  deriving Lean.ToExpr

def equal (q : Question) : Option Unit := do
  let left ← eval q.lhs
  let right ← eval q.rhs
  guard (left = right)

def Agrees (q : Question) := ∃ s, Evaluated q.lhs s ∧ Evaluated q.rhs s

theorem equal_iff : equal q = some () ↔ Agrees q := by
  constructor
  · intro ok
    obtain ⟨x,a,ok⟩ := unpack ok
    obtain ⟨y,b,ok⟩ := unpack ok
    cases allowed ok
    exact ⟨x,eval_iff.mp a,eval_iff.mp b⟩
  · rintro ⟨_,a,b⟩
    exact repack (eval_iff.mpr a) (repack (eval_iff.mpr b) (permit rfl))

def series : List Question → Option Unit
  | [] => some ()
  | q::qs => do
    equal q
    series qs

theorem series_iff : series qs = some () ↔ ∀ q ∈ qs, Agrees q := by
  induction qs with
  | nil => exact ⟨(fun _ _ no => nomatch no),fun _ => rfl⟩
  | cons q qs ih =>
    constructor
    · intro ok x mem
      obtain ⟨⟨⟩,first,more⟩ := unpack ok
      cases mem with
      | head => exact equal_iff.mp first
      | tail _ rest => exact ih.mp more _ rest
    · intro every
      exact repack (equal_iff.mpr (every q (.head _)))
        (ih.mpr (fun x m => every x (.tail _ m)))

end JsProof.Test262.StringUnits
