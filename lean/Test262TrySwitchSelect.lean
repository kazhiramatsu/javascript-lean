import Test262TryLoopTrace

/-!
Stateful CaseBlockEvaluation. The grammar allows at most one default. Scanning across that marker records the fallback suffix and continues evaluating selectors. A match chooses the current whole suffix without evaluating any of its remaining selectors. A thrown selector stops the scan with its updated state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CaseBlock
open GeneratorMeta (unpack repack)
abbrev Clause (A B : Type) := Option A × B
abbrev Selector (S A V : Type) := A → S → Option (Except V Bool × S)
abbrev Decision (S A B V : Type) := Except V (List (Clause A B)) × S
variable {S A B V : Type}

def select (eval : Selector S A V) :
    List (Clause A B) → List (Clause A B) → S → Option (Decision S A B V)
  | [],fallback,s => some (.ok fallback,s)
  | (none,b)::xs,_,s => select eval xs ((none,b)::xs) s
  | (some a,b)::xs,fallback,s => do
    let (r,t) ← eval a s
    match r with
    | .error x => pure (.error x,t)
    | .ok true => pure (.ok ((some a,b)::xs),t)
    | .ok false => select eval xs fallback t

inductive Selected (eval : Selector S A V) :
    List (Clause A B) → List (Clause A B) → S → Decision S A B V → Prop where
  | exhausted : Selected eval [] fallback s (.ok fallback,s)
  | defer : Selected eval xs ((none,b)::xs) s out →
      Selected eval ((none,b)::xs) fallback s out
  | thrown : eval a s = some (.error v,t) →
      Selected eval ((some a,b)::xs) fallback s (.error v,t)
  | matched : eval a s = some (.ok true,t) →
      Selected eval ((some a,b)::xs) fallback s (.ok ((some a,b)::xs),t)
  | miss : eval a s = some (.ok false,t) → Selected eval xs fallback t out →
      Selected eval ((some a,b)::xs) fallback s out

variable {eval : Selector S A V} {cs fb : List (Clause A B)} {s t : S} {out : Decision S A B V}

theorem selected_iff : select eval cs fb s = some out ↔ Selected eval cs fb s out := by
  constructor
  · induction cs generalizing s fb with
    | nil => intro hit;cases hit;exact .exhausted
    | cons c cs ih =>
      obtain ⟨test,b⟩ := c
      cases test with
      | none => exact fun hit => .defer (ih hit)
      | some a =>
        intro hit
        rw [select] at hit
        obtain ⟨⟨r,u⟩,step,hit⟩ := unpack hit
        cases r with
        | error x => cases hit;exact .thrown step
        | ok yes =>
          cases yes with
          | false => exact .miss step (ih hit)
          | true => cases hit;exact .matched step
  · intro chose
    induction chose with
    | exhausted => rfl
    | defer _ ih => exact ih
    | thrown ran => rw [select];exact repack ran rfl
    | matched ran => rw [select];exact repack ran rfl
    | miss ran _ ih => rw [select];exact repack ran ih

theorem Selected.unique {other} (left : Selected eval cs fb s out)
    (right : Selected eval cs fb s other) : out = other :=
  Option.some.inj ((selected_iff.mpr left).symm.trans (selected_iff.mpr right))

/-- A prefix of tested, non-default clauses, each of which missed.
    Selector evaluation can mutate the state on every step. -/
inductive Missed (eval : Selector S A V) : List (Clause A B) → S → S → Prop where
  | done : Missed eval [] x x
  | more : eval a x = some (.ok false,y) → Missed eval xs y z →
      Missed eval ((some a,b)::xs) x z

theorem Missed.skip {xs : List (Clause A B)} (no : Missed eval xs s t) :
    select eval (xs ++ cs) fb s = select eval cs fb t := by
  induction no with
  | done => rfl
  | more hit _ ih =>
    rw [List.cons_append,select,hit]
    exact ih

theorem after_default {xs ys : List (Clause A B)} {u w : S} {a b d}
    (before : Missed eval xs s t) (after : Missed eval ys t u)
    (yes : eval a u = some (.ok true,w)) :
    Selected eval (xs ++ (none,d)::(ys ++ (some a,b)::cs)) [] s (.ok ((some a,b)::cs),w) := by
  rw [←selected_iff,before.skip,select,after.skip]
  exact selected_iff.mpr (.matched yes)

theorem default_on_miss {xs ys : List (Clause A B)} {u : S} {d}
    (before : Missed eval xs s t) (after : Missed eval ys t u) :
    Selected eval (xs ++ (none,d)::ys) [] s (.ok ((none,d)::ys),u) := by
  rw [←selected_iff,before.skip,select]
  have skip := after.skip (cs := []) (fb := (none,d)::ys)
  rw [List.append_nil] at skip
  exact skip

end JsProof.Test262.CaseBlock
