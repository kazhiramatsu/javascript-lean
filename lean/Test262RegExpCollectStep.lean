import Test262RegExpCollectAppend

/-! The call and the push each pass their entire resulting heap to the
next operation. A null result consumes break without evaluating the
post-test. An abrupt completion has no transition in this profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCollect
open Objects
open Values (Text)
open StringScripts (World)
open RegExpMatchOrder (Log)
open RegExpCursor (Context argument invoke Invoked invoked)
open PostTest (Action)

structure Loop where
  receiver : Context
  log : Log
  input : Text
  bound : Option Nat

def keep (p : Loop) (h : World) (i : ObjectId) : Option (Action Exit × World) := do
  let t ← append p.log h i
  let a ← condition p.log t p.bound
  return (a,t)

theorem kept (ok : keep p h i = some (a,t)) :
    Appended p.log h i t ∧ Tested p.log t p.bound a := by
  obtain ⟨u,push,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,test,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨appended push,tested test⟩

def step (p : Loop) (h : World) : Option (Action Exit × World) :=
  match invoke p.receiver .exec h (argument p.input) with
  | some (.normal (.primitive .null),t) => some (.exit .missing,t)
  | some (.normal (.object i),t) => keep p t i
  | _ => none

inductive Step (p : Loop) (h : World) : Action Exit → World → Prop where
  | missing : Invoked p.receiver .exec h (argument p.input)
      (.normal (.primitive .null),t) → Step p h (.exit .missing) t
  | matched : Invoked p.receiver .exec h (argument p.input) (.normal (.object i),u) →
      Appended p.log u i t → Tested p.log t p.bound a → Step p h a t

theorem stepped (ok : step p h = some (a,t)) : Step p h a t := by
  unfold step at ok
  split at ok
  next hit => cases ok;exact .missing (invoked hit)
  next hit =>
    obtain ⟨effect,test⟩ := kept ok
    exact .matched (invoked hit) effect test
  next => cases ok

theorem stopped (ok : PostTest.Ran (Step p) h .stopped t) :
    ∃ n, p.bound = some n ∧ n ≤ RegExpMatchOrder.cursor t := by
  generalize why : Exit.stopped = reason at ok
  induction ok with
  | @stop h a t endStep =>
    subst a
    cases endStep with
    | matched _ _ test =>
      cases bound : p.bound with
      | none => rw [bound] at test;cases test
      | some n =>
        rw [bound] at test
        refine ⟨n,rfl,?_⟩
        have eq := test.2.2
        cases lt : decide (RegExpMatchOrder.cursor t < n) with
        | true => rw [lt] at eq;cases eq
        | false => exact Nat.le_of_not_lt (of_decide_eq_false lt)
  | next _ _ ih => exact ih why

end JsProof.Test262.RegExpCollect
