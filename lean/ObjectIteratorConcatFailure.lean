import ObjectIteratorConcat

/-!
A failed request cannot touch further iterables. The exposed state
after every later request remains completed, with the exact same
client data and a separate fresh iterator result each time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Concat
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)
variable {S : Type}

open Helper (Cell Memory Segment Answer Request phase finish finishClose completed)

def failed : Completion Value → Prop
  | .normal _ => False
  | _ => True

theorem failed_finish {p : ObjectId} {c : Segment S} (bad : failed (finish p c).1) :
    (finish p c).2 = phase c.2 .completed := by
  obtain ⟨exit,t⟩ := c
  cases exit with
  | normal v => cases v <;> cases bad
  | _ => rfl

theorem after_failure {ops : Hooks (Cell S)} {p is h q out}
    (ran : Resumed ops p is h q out) (available : h.extra.phase ≠ .executing)
    (bad : failed out.2.1) : out.2.2.extra.phase = .completed := by
  cases ran with
  | busy active => exact False.elim (available active)
  | stopped | before => cases bad
  | @start chunk state steps | @more _ chunk state steps =>
    change (finish p chunk.2).2.extra.phase = _
    rw [failed_finish bad]
    rfl
  | after => exact (Helper.finish_closes _ _).1

theorem later {a b : Hooks (Cell S)} {p is h q out tail t r}
    (ran : Resumed a p is h q out) (available : h.extra.phase ≠ .executing)
    (bad : failed out.2.1)
    (second : Resumed b p out.1 out.2.2 r (tail,t)) :
    tail = [] ∧ t.2.extra.phase = .completed ∧ t.2.extra.data = out.2.2.extra.data ∧
      ∃ i, t.1 = .normal (.object i) ∧ IteratorResult.Created out.2.2 p .undef true i t.2 :=
  stopped (after_failure ran available bad) second

theorem later_pair {a b c : Hooks (Cell S)} {p is h out tail t pending u}
    (ran : Resumed a p is h .next out) (available : h.extra.phase ≠ .executing)
    (bad : failed out.2.1)
    (second : Resumed b p out.1 out.2.2 .next (tail,t))
    (third : Resumed c p tail t.2 .leave (pending,u)) :
    u.2.extra.data = out.2.2.extra.data ∧
      ∃ i j, t.1 = .normal (.object i) ∧ u.1 = .normal (.object j) ∧ i ≠ j ∧
        IteratorResult.Created out.2.2 p .undef true i t.2 ∧
        IteratorResult.Created t.2 p .undef true j u.2 := by
  obtain ⟨_,done,data1,i,one,left⟩ := later ran available bad second
  obtain ⟨_,_,data2,j,two,right⟩ := stopped done third
  refine ⟨data2.trans data1,i,j,one,two,?_,left,right⟩
  intro eq
  cases eq
  have haveObj := left.2.1
  rw [right.1] at haveObj
  cases haveObj

end Concat

end JsProof.Objects.Iteration
