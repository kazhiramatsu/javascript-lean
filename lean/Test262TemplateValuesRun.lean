import Test262TemplateValuesEval

/-!
Script observations include one external counter assertion per counted
tag. An invalid escape in tagged syntax supplies a present undefined
array element. In untagged syntax it cannot pass Read.simple.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

inductive Basic where
  | simple (v expected : Text)
  | evaluated (s expected : Text)
  deriving Lean.ToExpr, Repr

def Basic.check : Basic → Bool
  | .simple a b => decide (a = b)
  | .evaluated s v => decide (Eval.contents s = some v)

def Basic.Observed (strict : Bool) : Basic → Prop
  | .simple a b => a = b
  | .evaluated s v =>
    EvalScopes.Resolved Eval.initial strict "eval" EvalScopes.global EvalScopes.evaluator
      Eval.initial.heap ∧ Eval.Parsed s v ∧ EvalResult.Performs Eval.engine true ⟨strict,true⟩
        (.primitive (.text s)) Eval.initial (.normal (.primitive (.text v))) Eval.initial

theorem Basic.check_iff (strict : Bool) {q : Basic} : q.check = true ↔ q.Observed strict := by
  cases q with
  | simple =>
    rw [check,Observed]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  | evaluated s v =>
    constructor
    · intro ok
      have read : Eval.contents s = some v := of_decide_eq_true ok
      exact ⟨Eval.resolved strict,Eval.parsed read,(Eval.performs strict s v).mp read⟩
    · rintro ⟨_,_,ran⟩
      exact decide_eq_true ((Eval.performs strict s v).mpr ran)

inductive Program where
  | basic (q : Basic)
  | counted (counter : Counter) (tags : List Tag) (last : Option Basic)
  | arrows (tags : List Tag)
  deriving Lean.ToExpr, Repr

def trailing : Option Basic → Bool
  | none => true
  | some q => q.check

def Trailing (strict : Bool) : Option Basic → Prop
  | none => True
  | some q => q.Observed strict

theorem trailing_iff (strict : Bool) {last} : trailing last = true ↔ Trailing strict last := by
  cases last with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some _ => exact Basic.check_iff strict

def check : Program → Bool
  | .basic q => q.check
  | .counted _ tags last => !tags.isEmpty && tags.all Tag.check && trailing last
  | .arrows tags => !tags.isEmpty && tags.all Tag.check

def Effects (strict : Bool) : Program → Prop
  | .basic q => q.Observed strict
  | .counted c tags last =>
    tags ≠ [] ∧ (∃ t, Counter.Sequence c (VariableGlobal.global c.name)
      Template.start 0 tags c.one t) ∧ Trailing strict last
  | .arrows tags => tags ≠ [] ∧ ∃ t, CallsAll Template.start 0 tags t

theorem nonempty {xs : List Tag} : (!xs.isEmpty) = true ↔ xs ≠ [] := by
  cases xs with
  | nil => exact ⟨fun h => (nomatch h),fun ne => False.elim (ne rfl)⟩
  | cons => exact ⟨fun _ e => (nomatch e),fun _ => rfl⟩

theorem check_iff (strict : Bool) {p : Program} : check p = true ↔ Effects strict p := by
  cases p with
  | basic q => exact Basic.check_iff strict
  | counted c tags last =>
    rw [check,Effects,Bool.and_eq_true,Bool.and_eq_true,nonempty,trailing_iff strict]
    constructor
    · rintro ⟨⟨ne,calls⟩,tail⟩
      exact ⟨ne,(Counter.counted ne).mp calls,tail⟩
    · rintro ⟨ne,calls,tail⟩
      exact ⟨⟨ne,(Counter.counted ne).mpr calls⟩,tail⟩
  | arrows =>
    rw [check,Effects,Bool.and_eq_true,nonempty,all_iff ready]

end JsProof.Test262.TemplateValues
