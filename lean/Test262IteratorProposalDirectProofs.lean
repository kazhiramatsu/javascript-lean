import Test262IteratorProposalDirect

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalDirect
open Objects
open IteratorTrace (Memory Cell Response)
open IteratorProposalSteps (eager)
open IteratorProposalCall (beginCall Bound linked)
open Iteration.Proposal (Verdict Started Visits beginAt validate start_iff visited)
open GeneratorMeta (guarded)

theorem prepared {ops h m self actual borrow out}
    (ok : getRecord ops h m self actual borrow = some out) :
    (borrow = true → Bound h m) ∧
    Started (context ops) h (actual.args m) self out := by
  cases borrow with
  | false => exact ⟨(fun bad => by cases bad),start_iff.mp ok⟩
  | true =>
    change beginCall (context ops) h m (self::actual.list) = some out at ok
    unfold beginCall at ok
    obtain ⟨_,found,ran⟩ := Assign.bind_some_iff.mp ok
    refine ⟨fun _ => linked (guarded found),?_⟩
    obtain ⟨x,y⟩ := actual
    cases y <;> exact start_iff.mp ran

inductive Continued (ops : Assignment.Closing.Hooks Cell) :
    Verdict → Iteration.Guard.Prepared Cell → Response → Prop where
  | eager (steps : Visits ops r (beginAt (.search v n)) h z)
      (result : IteratorProposalSteps.eager z = some out) :
      Continued ops (.accept (.search v n)) (.normal (k,r),h) out
  | chunks : Continued ops (.accept (.chunks n)) (.normal (k,r),h) (lazy h)
  | windows : Continued ops (.accept (.windows n a)) (.normal (k,r),h) (lazy h)
  | typeError : Continued ops verdict (.typeError,h) (.typeError,h)
  | thrown : Continued ops verdict (.throwValue e,h) (.throwValue e,h)

theorem resumed {ops verdict ready out} (ok : resume ops verdict ready = some out) :
    Continued ops verdict ready out := by
  obtain ⟨status,h⟩ := ready
  cases status with
  | typeError => cases ok; exact .typeError
  | throwValue => cases ok; exact .thrown
  | normal kr =>
    obtain ⟨k,r⟩ := kr
    cases verdict with
    | reject => cases ok
    | accept p =>
      cases p with
      | chunks => cases ok; exact .chunks
      | windows => cases ok; exact .windows
      | search =>
        obtain ⟨_,ran,answer⟩ := Assign.bind_some_iff.mp ok
        exact .eager (visited ran) answer

def Invoked (ops : Assignment.Closing.Hooks Cell) (h : Memory) (self : GeneratorMeta.V)
    (borrow : Bool) (a : Arguments) (out : Response) :=
  ∃ actual ready, eval a = some actual ∧ (borrow = true → Bound h a.method) ∧
    Started (context ops) h (actual.args a.method) self ready ∧
    Continued ops (validate (actual.args a.method)) ready out

theorem invoked {ops h self borrow a out} (ok : invoke ops h self borrow a = some out) :
    Invoked ops h self borrow a out := by
  unfold invoke at ok
  obtain ⟨actual,args,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ready,captured,done⟩ := Assign.bind_some_iff.mp ok
  have p := prepared captured
  exact ⟨actual,ready,args,p.1,p.2,resumed done⟩

end JsProof.Test262.IteratorProposalDirect
