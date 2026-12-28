import Test262RegExpArray
import Test262RegExpIdentity

/-! A script checks a nullable exec result with a null guard and
a strict inequality. Only a non-null result can trigger the element
read. A successful guard check rules out the entire diagnostic throw
body for every implementation of that body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuard
open Objects
open Values (Text)
open RegExpCore (AnswerId)
open StringScripts (World State getter)

def either (read : ObjectId → Option Bool) : AnswerId → Option Bool
  | none => some true
  | some i => read i

def mismatch (h : World) (index : Nat) (expected : Text) (i : ObjectId) : Option Bool :=
  match StringMutation.read h i (Assign.indexKey index) with
  | some (.primitive d,_) => some (!Harness.strict d (.text expected))
  | _ => none

def condition (h : World) (a : AnswerId) (index : Nat) (expected : Text) :=
  either (mismatch h index expected) a

def branch (h : World) (c : Option Bool) (fail : World → Option (Outcome State Unit)) :=
  match c with
  | some true => fail h
  | some false => some (.normal (),h)
  | none => none

def skip (h : World) (a : AnswerId) (index : Nat) (s : Text) :=
  decide (condition h a index s = some false)

structure Skipped (h : World) (a : AnswerId) (index : Nat) (s : Text) : Prop where
  read : ∃ i, a = some i ∧ RegExpUnit.external a ≠ .primitive .null ∧
    Get getter h i (Assign.indexKey index) (.object i) 3 (.normal (.primitive (.text s)),h)
  same : condition h a index s = some false
  inert : ∀ fail, branch h (condition h a index s) fail = some (.normal (),h)

theorem null_first (read : ObjectId → Option Bool) (h : World) (body : World → Option (Outcome State Unit)) :
    either read none = some true ∧ branch h (either read none) body = body h := ⟨rfl,rfl⟩

theorem skipped (ok : skip h a index s = true) : Skipped h a index s := by
  have observed := of_decide_eq_true ok
  refine ⟨?_,observed,fun fail => by rw [observed];rfl⟩
  cases a with
  | none => cases observed
  | some i =>
    change mismatch h index s i = some false at observed
    unfold mismatch at observed
    split at observed
    next d u hit =>
      have frame := RegExpExecReuse.preserved hit
      subst u
      have strict : Harness.strict d (.text s) = true := by
        cases eq : Harness.strict d (.text s) with
        | false => rw [eq] at observed;cases observed
        | true => rfl
      have equal : d = .text s := by
        cases d <;> exact of_decide_eq_true strict
      subst d
      exact ⟨i,rfl,(fun bad => by cases bad),StringMutation.read_iff.mp hit⟩
    next => cases observed

end JsProof.Test262.RegExpGuard
