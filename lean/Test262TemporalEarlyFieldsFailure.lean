import Test262TemporalEarlyFieldsRead

/-!
Decompose the actual field trace into the successful prefix, the first non-positive integer day or month and the untouched suffix. A successful traversal of the same data in any other heap is impossible.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEarlyFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Caught)
open TemporalTypes (Part Bag Stored Clean Access Seen)
variable {S T : Type} {w t u z : World S} {i j : ObjectId} {f : Family}
variable {r : Realm} {strict : Bool} {xs : Bag} {ks : List Part}

open TemporalTypes (order Atom)

theorem finite (ok : xs.all literal = true) (k : Part) :
    TemporalTypes.lookup k xs ≠ some .inf := by
  induction xs with
  | nil => intro eq; cases eq
  | cons a xs ih =>
    obtain ⟨name,value⟩ := a
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [TemporalTypes.lookup]
    split
    · intro hit
      cases hit
      have bad : literal (name,.inf) = false := by cases name <;> rfl
      rw [bad] at ok
      cases ok.1
    · exact ih ok.2

theorem offending {k : Part} {a : Option Atom}
    (ok : TemporalTypes.Result k a .range) (safe : a ≠ some .inf) :
    (k = .day ∨ k = .month) ∧ ∃ z, a = some (.int z) ∧
      (Literal.integer z).Exact ∧ z ≤ 0 := by
  cases ok with
  | negative exactInt part sign => exact ⟨part,_,rfl,exactInt,sign⟩
  | infinity => exact False.elim (safe rfl)

structure Failed (w : World S) (i : ObjectId) (xs : Bag) (ks : List Part) : Prop where
  reads : Access w i xs ks .range
  first : ∃ pre k rest n, ks = pre ++ k :: rest ∧ Access w i xs pre .proceed ∧
    (k = .day ∨ k = .month) ∧ (Literal.integer n).Exact ∧ n ≤ 0 ∧ Seen w i k (some (.int n))
  terminal : ∀ (T : Type) (t : World T) (j : ObjectId), ¬Access t j xs ks .proceed

theorem failed (bag : Stored r xs i w) (clean : Clean r w) (ok : bad f xs = true) :
    Failed w i xs (order false f) := by
  simp only [bad,Bool.and_eq_true,decide_eq_true_eq] at ok
  have reads := TemporalTypes.access bag clean ok.2
  obtain ⟨pre,k,rest,eq,earlier,seen,fail⟩ := reads.first
  obtain ⟨part,n,hit,safe,neg⟩ := offending fail (finite ok.1.2 k)
  rw [hit] at seen
  exact ⟨reads,⟨pre,k,rest,n,eq,earlier,part,safe,neg,seen⟩,
    fun _ _ _ h => by cases reads.unique h⟩

end JsProof.Test262.TemporalEarlyFields
