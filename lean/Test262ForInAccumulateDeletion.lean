import Test262ForInAccumulateRemaining

/-!
The outer property read takes place after the inner erasing
loop. The second helper call receives the updated object, with no
remaining match. Result independence uses only the post-deletion
membership and uniqueness conditions from Remaining.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)

def appended (v : Text) (s : State) : State :=
  ⟨some ca,s.output ++ v⟩

def afterFirst (s : State) : State :=
  ⟨some aa,s.output ++ ascii "aa1"⟩

def complete (s : State) := appended (ascii "ca3") (afterFirst s)

def final (p : Bool) (s : State) : Outcome State :=
  ⟨[aa,ca],.normal (some (.text (complete s).output)),reduced p (complete s)⟩

theorem written (p : Bool) (s : State) :
    deleting aa (before p s) =
      some (.normal (some (.text (afterFirst s).output)),reduced p (afterFirst s)) ∧
    deleting ca (reduced p (afterFirst s)) =
      some (.normal (some (.text (complete s).output)),reduced p (complete s)) := by
  constructor
  · rw [deleting,first_call]
    rfl
  · rw [deleting,later_call]
    rfl

theorem executed (p : Bool) (s : State) :
    ForInReturn.run deleting [] 7 .undef (before p s) (start 0) = some (final p s) := by
  cases p <;> rfl

theorem result_all_orders {p s outer inner}
    (client : Remaining (reduced p s) [aa] outer)
    (helper : Remaining (reduced p s) [ba,aa] inner) :
    aa :: outer = (final p s).keys ∧
    erase (before p s) = some (aa :: ba :: inner,reduced p s) ∧
    erase (reduced p (afterFirst s)) = some (aa :: outer,reduced p (afterFirst s)) ∧
    ForInReturn.run deleting [] 7 .undef (before p s) (start 0) = some (final p s) := by
  obtain ⟨rfl,rfl⟩ := all_orders client helper
  exact ⟨rfl,first_call ..,later_call ..,executed ..⟩

theorem emitted (p : Bool) :
    (final p {}).heap.extra.output = ascii "aa1ca3" ∧
    (final p {}).heap.extra.index = some ca := ⟨rfl,rfl⟩

end JsProof.Test262.ForInAccumulate
