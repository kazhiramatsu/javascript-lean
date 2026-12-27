import Test262ForOfUsingReport
import Test262ForOfScopeLoops

/-!
Indexed writes in f[i++] persist. Empty disposable methods cannot
inspect or mutate the array, so the final table is the projection of
the closure stream. Every increment in the source is exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
open Lexical (Memory Table Closure assign callAt invokeList)

def store : Nat → Table → List Closure → Table
  | _,t,[] => t
  | n,t,f::fs => store (n+1) (assign t n f) fs

def collectAt (h : Memory) (t : Table) : Nat → Nat → List (Option Lexical.Answer)
  | _,0 => []
  | n,count+1 => callAt h t n :: collectAt h t (n+1) count

theorem keeps (h t fs) {i n : Nat} (prior : i < n) :
    callAt h (store n t fs) i = callAt h t i := by
  induction fs generalizing n t with
  | nil => rfl
  | cons f fs ih =>
    rw [store,ih _ (Nat.lt_succ_of_lt prior)]
    rw [callAt,assign,Lexical.atIndex,ite_eq_right (Nat.ne_of_lt prior)]
    rfl

theorem saved (h n t fs) :
    collectAt h (store n t fs) n fs.length = invokeList h fs := by
  induction fs generalizing n t with
  | nil => rfl
  | cons f fs ih =>
    rw [List.length_cons,collectAt,store,keeps _ _ _ (Nat.lt_succ_self _),Lexical.assigned,
      ih]
    rfl

theorem History.count {kind old h xs t fs seen} (run : History kind old h xs t fs seen) :
    fs.length = xs.length := by
  have eq := run.result.2
  have len := congrArg List.length eq
  rw [invokeList,Lexical.answers,List.length_map,List.length_map,List.length_map] at len
  exact len

theorem History.saved_calls {kind old h xs t fs seen}
    (run : History kind old h xs t fs seen) :
    collectAt t (store 0 [] fs) 0 xs.length = Lexical.answers (xs.map value) := by
  have calls := saved t 0 [] fs
  rw [run.count] at calls
  exact calls.trans run.result.2

theorem History.counter {kind old h xs t fs seen}
    (run : History kind old h xs t fs seen) (small : xs.length ≤ 2^53) :
    (Values.Number.ofNat fs.length).finiteUnits = some (false,xs.length * 2^1074) := by
  rw [run.count]
  exact Values.Number.natural_exact small

end JsProof.Test262.ForOf.Using
