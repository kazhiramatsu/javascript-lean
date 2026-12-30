import Test262IntlIterableCalls
import ObjectIntlPartsArray

/-!
Check the exception constructor and the post-call properties against
the actual completion. A pending TypeError can suppress a second throw
from return, but it cannot suppress a failed test assertion in our proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values Objects


open Intl.StringList (Items)
open Intl.ListParts (Preserved)

def slot (h : Memory) (key : Key) (v : V) :=
  match h.node iteratorId with
  | none => false
  | some obj => decide (obj.own key = some (Descriptor.fresh v))

def checkState (ck : Checks) (h : Memory) :=
  h.extra.valid && (match ck.count with
    | none => true
    | some n => slot h countKey (number n)) &&
    (!ck.closed || slot h closedKey (flag true))

def checkExit (expected : Expected) (exit : Objects.Completion Items) (h : Memory) :=
  match expected,exit with
  | .success,.normal xs => decide (xs.length ≤ 8)
  | .type,.typeError => true
  | .custom,.throwValue (.object i) =>
    match Objects.get silent h i (key "constructor") (.object i) 2 with
    | some (.normal (.object id),_) => decide (id = errorCtor)
    | _ => false
  | _,_ => false

def checks (ck : Checks) (r : Outcome Log Items) :=
  checkState ck r.2 && checkExit ck.exit r.1 r.2

def Slot (h : Memory) (k : Key) (v : V) :=
  ∀ t, Preserved h t → ∀ call, Get call t iteratorId k source 1 (.normal v,t)

structure StateChecks (ck : Checks) (h : Memory) : Prop where
  callbacks : h.extra.valid = true
  countRead : ∀ n, ck.count = some n → Slot h countKey (number n)
  closeRead : ck.closed = true → Slot h closedKey (flag true)

theorem own {h : Memory} {k : Key} {v : V} (ok : slot h k v = true) : Slot h k v := by
  rw [slot] at ok
  split at ok
  · cases ok
  · next obj found =>
    intro t frame call
    exact ⟨some ⟨iteratorId,Descriptor.fresh v⟩,.own (frame.2 _ _ found) (of_decide_eq_true ok),.data⟩

theorem observed {ck h} (ok : checkState ck h = true) : StateChecks ck h := by
  rw [checkState,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,?_,?_⟩
  · intro n read
    have fine := ok.1.2
    rw [read] at fine
    exact own fine
  · intro yes
    rcases ok.2 with bad|good
    · rw [bad] at yes; cases yes
    · exact own good

inductive Verdict (h : Memory) : Expected → Objects.Completion Items → Prop where
  | ok {xs : Items} (small : xs.length ≤ 8) : Verdict h .success (.normal xs)
  | type : Verdict h .type .typeError
  | custom (actual : Get silent h i (key "constructor") (.object i) 2
      (.normal (.object errorCtor),t)) : Verdict h .custom (.throwValue (.object i))

theorem verdict {expected exit h} (ok : checkExit expected exit h = true) :
    Verdict h expected exit := by
  cases expected <;> cases exit <;> try contradiction
  · exact .ok (of_decide_eq_true ok)
  · next x =>
    cases x with
    | primitive | symbol => cases ok
    | object i =>
      change (match Objects.get silent h i (key "constructor") (.object i) 2 with
      | some (.normal (.object id),_) => decide (id = errorCtor)
      | _ => false) = true at ok
      split at ok
      · next id t read =>
        have eq := of_decide_eq_true ok
        cases eq
        exact .custom (get_iff.mpr read)
      · cases ok
  · exact .type

end JsProof.Test262.IntlIterable
