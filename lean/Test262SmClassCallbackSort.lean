import Test262SmClassCallbackDeny
import ObjectArraySortAbort

/-!
SortIndexedProperties collects three defined values. Project the chosen comparison queries through the shared abrupt schedule. Its testError label records the abrupt query whose actual completion is separately identified as TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCallback
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)
open SmClassDirect (blocked classOps Continuation)
open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open Objects.Iteration
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort.Abort (Allowed active calls trace)

def base (p : Program) := TargetSuper.fresh TargetSuper.origin p.comparator 2 SmSuperSpread.initial
def itemsObject (p : Program) := Arrays.build (some 4) 3 (p.items.map some)
def heap (p : Program) := ((base p).allocate (itemsObject p)).2

def observed (p : Program) (k : Key) (v : V) :=
  Get deny (heap p) 10 k (.object 10) (heap p).nodes.length (.normal v,heap p)

structure Collected (p : Program) : Prop where
  literal : SmSuperSpread.Allocated (base p) p.items 10 (heap p)
  comparator : (heap p).node 9 = some (TargetSuper.constructor p.comparator 2 1 8)
  length : observed p lengthKey (num 3)
  reads : observed p (indexKey 0) (num p.first) ∧ observed p (indexKey 1) (num p.second) ∧
    observed p (indexKey 2) (num p.third)

theorem collected (p : Program) : Collected p :=
  ⟨SmSuperSpread.array_iff.mp rfl,rfl, Indexed.get_data rfl deny,
    Indexed.get_data rfl deny, Indexed.get_data rfl deny, Indexed.get_data rfl deny⟩

theorem present {p : Program} (ok : x ∈ p.items) : x ≠ Objects.Value.undef := by
  rcases List.mem_cons.mp ok with rfl|more
  · intro h; cases h
  rcases List.mem_cons.mp more with rfl|more
  · intro h; cases h
  rcases List.mem_cons.mp more with rfl|more
  · intro h; cases h
  cases more

structure Stopped (p : Program) (q : Query) (qs : List Query) : Prop where
  item : q.1 ∈ p.items ∧ q.2 ∈ p.items
  chosen : active (q::qs) = q :: active qs
  denied : Blocked (heap p) 9 (issue q).args
  unchanged : ∀ body, Invocation.apply (classOps 9 body) (heap p)
    (issue q).receiver (issue q).args (.object 9) = some (.typeError,heap p)
  once : trace 1 (q::qs) = ⟨1,[issue q],.testError⟩

theorem stopped {p : Program} {q : Query} {qs : List Query}
    (admissible : Allowed p.items (q::qs)) : Stopped p q qs := by
  have both := admissible q (.head _)
  have call : calls q = true := decide_eq_true ⟨present both.1,present both.2⟩
  have ran : active (q::qs) = q :: active qs := by
    rw [active,List.filter_cons,call,ite_eq_left rfl]
    rfl
  refine ⟨both,ran,denied _ _ _,fun body => (blocked _ _ _ _ body).2.2.1,?_⟩
  rw [trace,ran]
  rfl

theorem nonempty_iff (p : Program) (qs : List Query)
    (admissible : Allowed p.items qs) :
    (trace 1 qs).completion = .testError ↔ qs ≠ [] := by
  cases qs with
  | nil => exact ⟨(fun h => nomatch h),fun h => False.elim (h rfl)⟩
  | cons q qs =>
    rw [(stopped admissible).once]
    exact ⟨(fun _ h => nomatch h),fun _ => rfl⟩

end JsProof.Test262.SmClassCallback
