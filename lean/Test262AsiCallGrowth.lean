import Test262AsiCallTerm

/-!
Evaluation depth is a search limit. A successful term evaluation
determines the same value, calls and final heap at every larger depth.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call
open GeneratorMeta (V num key)
open BinaryScript (World)
open JsProof.Objects (ObjectId)

def Refines (f g : Eval) := ∀ e env s out, f e env s = some out → g e env s = some out

theorem completed {f g : Eval} (h : Refines f g) {s v x out}
    (ok : invoke f s v x = some out) : invoke g s v x = some out := by
  cases v with
  | primitive _ | symbol _ => cases ok
  | object id =>
    dsimp only [invoke] at ok ⊢
    cases h1 : lookup s id with
    | none => rw [h1] at ok; cases ok
    | some fn =>
      simp only [h1,Option.bind_eq_bind,Option.bind] at ok ⊢
      cases h2 : enter {s with calls := (id,x)::s.calls}
          (bind fn.formal (x.getD .undef) fn.env) fn.store with
      | none => rw [h2] at ok; cases ok
      | some t =>
        rw [h2] at ok
        dsimp only at ok ⊢
        cases h3 : fn.result with
        | none => rw [h3] at ok; exact ok
        | some e => rw [h3] at ok; exact h e _ _ _ ok

private theorem advance {a b : Result} {f g : V × Memory → Result} {out}
    (left : ∀ p, a = some p → b = some p)
    (right : ∀ p, f p = some out → g p = some out)
    (ok : a.bind f = some out) : b.bind g = some out := by
  cases a with
  | none => cases ok
  | some v =>
    rw [left v rfl]
    exact right v ok

theorem monotone {f g} (h : Refines f g) : Refines (next f) (next g) := by
  intro e env s out
  cases e <;> simp only [next,Option.bind_eq_bind]
  all_goals try exact id
  case field =>
    apply advance (h _ _ _)
    exact fun _ => id
  case record =>
    apply advance (h _ _ _)
    exact fun _ => id
  case arithmetic =>
    apply advance (h _ _ _)
    rintro ⟨a,t⟩
    apply advance (h _ _ _)
    exact fun _ => id
  case invoke arg =>
    apply advance (h _ _ _)
    rintro ⟨a,t⟩
    cases arg with
    | none => exact completed h
    | some e =>
      apply advance (h _ _ _)
      rintro ⟨b,u⟩
      exact completed h

theorem increase (n) : Refines (eval n) (eval (n+1)) := by
  induction n with
  | zero => intro e env s out ok; cases ok
  | succ n ih => exact monotone ih

theorem stable (h : n ≤ m) : Refines (eval n) (eval m) := by
  induction h with
  | refl => exact fun _ _ _ _ => id
  | step _ ih => exact fun e env s out ok => increase _ e env s out (ih e env s out ok)

def Evaluates (e : Term) (env : Env) (s : Memory) (out : V × Memory) :=
  ∃ fuel, eval fuel e env s = some out

theorem Evaluates.unique (x : Evaluates e env s a) (y : Evaluates e env s b) : a = b := by
  obtain ⟨n,ha⟩ := x
  obtain ⟨m,hb⟩ := y
  have u := stable (Nat.le_max_left n m) _ _ _ _ ha
  have v := stable (Nat.le_max_right n m) _ _ _ _ hb
  exact Option.some.inj (u.symm.trans v)

end Call

end JsProof.Test262.Asi
