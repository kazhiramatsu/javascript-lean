import Test262TemporalTypesOrder

/-!
Trace an ordered sequence of Gets with a conversion after each one.
A range failure is terminal. There is no rule that can skip it.
Timing of an exception is independent of the expected assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

inductive Access (w : World S) (i : ObjectId) (xs : Bag) : List Part → Stage → Prop where
  | done : Access w i xs [] .proceed
  | more {k ks out} : Seen w i k (lookup k xs) → Result k (lookup k xs) .proceed →
      Access w i xs ks out → Access w i xs (k::ks) out
  | stop {k ks} : Seen w i k (lookup k xs) → Result k (lookup k xs) .range →
      Access w i xs (k::ks) .range

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {i : ObjectId} {xs : Bag} {ks : List Part} {stage : Stage}

theorem access (h : Stored r xs i w) (clean : Clean r w) (ok : scan xs ks = some stage) :
    Access w i xs ks stage := by
  induction ks with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [scan] at ok
    cases c : convert k (lookup k xs) with
    | none => rw [c] at ok; cases ok
    | some v =>
      have yes := converted c
      rw [c] at ok
      cases v with
      | range => cases ok; exact .stop (h.read clean k) yes
      | proceed => exact .more (h.read clean k) yes (ih ok)

theorem Result.unique {k a} (h : Result k a .range) (g : Result k a .proceed) : False := by
  cases h with
  | infinity => cases g
  | negative _ key neg =>
    cases g with
    | exactInt _ _ ok => exact ok ⟨key,neg⟩

theorem Access.unique {w' : World T} {j} {other}
    (h : Access w i xs ks stage) (g : Access w' j xs ks other) : stage = other := by
  induction h generalizing other with
  | done => cases g; rfl
  | stop _ bad =>
    cases g with
    | more _ good _ => exact False.elim (bad.unique good)
    | stop => rfl
  | more _ good _ ih =>
    cases g with
    | stop _ bad => exact False.elim (bad.unique good)
    | more _ _ rest => exact ih rest

theorem Access.first {ks} (h : Access w i xs ks .range) :
    ∃ start k rest, ks = start ++ k::rest ∧ Access w i xs start .proceed ∧
      Seen w i k (lookup k xs) ∧ Result k (lookup k xs) .range := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    cases h with
    | stop seen bad => exact ⟨[],_,_,rfl,.done,seen,bad⟩
    | more seen good tail =>
      obtain ⟨ys,k',zs,eq,before,hit,fail⟩ := ih tail
      exact ⟨k::ys,k',zs,congrArg (List.cons k) eq,.more seen good before,hit,fail⟩

end JsProof.Test262.TemporalTypes
