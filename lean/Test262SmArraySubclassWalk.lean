import Test262SmArraySubclassPull

/-!
Interleave the consumer and iterator, prove all existing heap nodes unchanged, and account for the iterator, live results and final completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


-- Every yielded value is checked before the next resume. The return
-- value of testArrs is undefined, so only pre-call objects may escape.
inductive Walk : Nat → Nat → Store → Store → Prop where
  | done (last : Indexed.resume25 layout (state h i) = some (finalStep h i))
      (ended : (finalStep h i).2.cursor.source = none)
      (made : IteratorResult.Created h 0 .undef true h.nodes.length (finalStep h i).2.heap)
      (finished : Get deny (finalStep h i).2.heap h.nodes.length IteratorResult.doneKey
        (.object h.nodes.length) 1 (.normal (flag true),(finalStep h i).2.heap)) :
      Walk i 0 h (finalStep h i).2.heap
  | item (hit : Check h i) (rest : Walk (i+1) k (liveStep h i).2.heap t) :
      Walk i (k+1) h t

variable {c : String} {label : Option V} {n i k : Nat} {o : Object} {h t : Store}

theorem Walk.retains (ok : Walk i k h t) :
    ∀ j obj, h.node j = some obj → t.node j = some obj := by
  induction ok with
  | done _ _ fresh _ => exact fresh.2.2.1
  | item hit _ ih => exact fun j a yes => ih j a (hit.fresh.2.2.1 _ _ yes)

theorem Walk.temporary (ok : Walk i k h t) :
    t.nodes.length = h.nodes.length + (k+1) := by
  induction ok with
  | done =>
    change (_ ++ [_]).length = _
    rw [List.length_append]
    rfl
  | item _ _ ih =>
    rw [ih]
    change (_ ++ [_]).length + _ = _
    rw [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1]
    rfl

theorem Roster.walk (ok : Roster c label h o n) (eq : i + k = n) :
    ∃ t, Walk i k h t := by
  induction k generalizing i h with
  | zero =>
    have same : i = n := eq
    subst i
    have fresh := IteratorResult.created h 0 .undef true
    exact ⟨_,.done ok.exhaust rfl fresh (fresh.reads deny).2⟩
  | succ k ih =>
    have nextEq : i+1+k = n := by rw [Nat.add_assoc,Nat.add_comm 1];exact eq
    have lt : i < n := nextEq ▸ Nat.le_add_right (i+1) k
    obtain ⟨hit,after⟩ := ok.check lt
    obtain ⟨t,rest⟩ := ih after nextEq
    exact ⟨_,.item hit rest⟩

def arena (h : Store) := (h.allocate SmSuperSpread.iterator).2

structure Observed (h : Store) (n : Nat) (t : Store) : Prop where
  iterator : Get deny h 12 SmSuperSpread.symbol (.object 12) 2 (.normal (.object 5),h)
  allocated : h.node h.nodes.length = none ∧ (arena h).node h.nodes.length = some SmSuperSpread.iterator
  next : Get deny (arena h) h.nodes.length (key "next") (.object h.nodes.length) 2
    (.normal (.object 7),arena h)
  walk : Walk 0 n (arena h) t
  results : t.nodes.length = h.nodes.length + (n+2)
  frame : ∀ j obj, h.node j = some obj → t.node j = some obj

theorem Live.observed (ok : Live c label h n) : ∃ t, Observed h n t := by
  obtain ⟨a,r⟩ := ok.roster
  have opened := r.allocated SmSuperSpread.iterator
  obtain ⟨t,walk⟩ := opened.walk (Nat.zero_add n)
  refine ⟨_,r.iterator,⟨h.allocate_fresh SmSuperSpread.iterator,h.node_allocate _⟩,?_,walk,?_,
    fun j o hit => walk.retains j o (Heap.allocate_preserves hit _)⟩
  · exact ⟨_,.parent (h.node_allocate SmSuperSpread.iterator) rfl rfl
      (.own opened.stable.iter rfl),.data⟩
  · rw [walk.temporary]
    change (_ ++ [_]).length + _ = _
    rw [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1]

end JsProof.Test262.SmArraySubclass
