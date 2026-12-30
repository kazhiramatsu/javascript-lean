import Test262StringReplaceStaticsLambda

/-! The template and the expected value are evaluated separately as
left-associated concatenations of primitive strings. The search value
is a primitive String and has no @@replace hook in this realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)
open Strings.Functional (Job)
open Strings.Replacement (positions)

def hidden (s : Text) : Prop :=
  Get StringScripts.getter StringScripts.initial 13
    (.symbol Symbols.Constant.replace.id) (.primitive (.text s)) 2
      (.normal .undef,StringScripts.initial)

theorem builtin (q : Action) : StringReplace.Listed .once ∧ hidden q.needle :=
  ⟨StringReplace.listed _,get_iff.mpr rfl⟩

def combine (acc : Text) : List Text → Option Text
  | [] => some acc
  | x :: xs => if allowed x && allowed (acc ++ x) then combine (acc ++ x) xs else none

inductive Combined : Text → List Text → Text → Prop
  | done : Combined acc [] acc
  | add : Text.Representable x → Text.Representable (acc ++ x) →
      Combined (acc ++ x) xs result → Combined acc (x :: xs) result

theorem combined (ok : combine acc words = some result) : Combined acc words result := by
  induction words generalizing acc with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    rw [combine] at ok
    split at ok
    next good =>
      obtain ⟨single,both⟩ := Bool.and_eq_true_iff.mp good
      exact .add (allowed_iff.mp single) (allowed_iff.mp both) (ih ok)
    next => cases ok

structure Substitution where
  replacement : List Text
  expected : List Text
  deriving Repr, Lean.ToExpr

def run (q : Action) (p : Substitution) : Option Text := do
  let k ← combine [] p.replacement
  let result ← StringReplace.build .once q.text q.needle k
  let want ← combine [] p.expected
  if result = want then some result else none

def Applied (q : Action) (p : Substitution) : Prop :=
  ∃ k out, Combined [] p.replacement k ∧
    Strings.Replacement.Replaced .once q.text q.needle k out ∧ Text.Representable out ∧
    Combined [] p.expected out

theorem applied (ok : (run q p).isSome = true) : Applied q p := by
  cases step : run q p with
  | none => rw [step] at ok;cases ok
  | some output =>
    obtain ⟨k,start,rest⟩ := Assign.bind_some_iff.mp step
    obtain ⟨value,eval,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨want,target,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next eq =>
      cases eq
      obtain ⟨built,valid⟩ := StringReplace.built eval
      exact ⟨_,_,combined start,built,valid,combined target⟩
    next => cases done

inductive AppliedAll (q : Action) : List Substitution → Prop
  | done : AppliedAll q []
  | next : Applied q p → AppliedAll q ps → AppliedAll q (p :: ps)

theorem appliedAll (ok : ps.all (fun p => (run q p).isSome) = true) : AppliedAll q ps := by
  induction ps with
  | nil => exact .done
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at ok
    exact .next (applied ok.1) (ih ok.2)

end JsProof.Test262.StringReplaceStatics
