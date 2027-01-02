import JSourceCallTreeRecord

/-!
Left-to-right argument evaluation threads the heap from one expression
to the next. An earlier call's private records survive the later operands.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

structure Evaluated (cfg : Input) (st : St) (cx : Ctx) (n : Nat)
    (q : Code) (x : Flow.Val) (post : St) : Prop where
  input : Nested.Entry st cx n x
  read : Evaluation cfg st cx (expression q).val post (.val (value x q))
  response : Response cfg st cx (expression q).val (DefaultCall.answer post (value x q))
  counter : Allocation post.val (endAt n q)
  prior : Pipeline.Prior st.val post.val
  records : Recorded post.val (sites n x q)

structure Arguments (cfg : Input) (st : St) (cx : Ctx) (n : Nat)
    (args : List Code) (x : Flow.Val) (post : St) : Prop where
  ordered : Invoke.Ordered cfg cx st (operands args) post (values x args)
  counter : Allocation post.val (endArgs n args)
  prior : Pipeline.Prior st.val post.val
  records : Recorded post.val (children n x args)

theorem receiver (cfg : Input) (entry : Nested.Entry st cx n x) :
    Evaluated cfg st cx n .input x st :=
  ⟨entry,entry.read cfg,entry.response cfg,entry.counter,⟨fun _ _ => rfl,fun _ _ => rfl⟩,
    fun _ h => by cases h⟩

theorem empty (cfg : Input) (entry : Nested.Entry st cx n x) :
    Arguments cfg st cx n [] x st :=
  ⟨.nil entry.basis.state,entry.counter,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ h => by cases h⟩

theorem Evaluated.resume (h : Evaluated cfg st cx n q x after) :
    Nested.Entry after cx (endAt n q) x :=
  ⟨h.input.basis.later h.read.final h.read.frame,h.counter,h.input.context.later h.read.frame,
    h.input.capture,h.input.subject⟩

theorem prepend (first : Evaluated cfg st cx n q x mid)
    (tail : Arguments cfg mid cx (endAt n q) args x after) :
    Arguments cfg st cx n (q :: args) x after := by
  refine ⟨.cons first.read tail.ordered,?_,prior_trans first.prior first.read.frame tail.prior,?_⟩
  · rw [cons_end]
    exact tail.counter
  · intro a mem
    rw [children] at mem
    rcases List.mem_append.mp mem with early|late
    · exact inherited first.records tail.prior _ early
    · exact tail.records _ late

theorem Arguments.enter (h : Arguments cfg st cx n args x after) (entry : Nested.Entry st cx n x) :
    Nested.Entry after cx (endArgs n args) x :=
  ⟨entry.basis.later h.ordered.final h.ordered.frame,h.counter,entry.context.later h.ordered.frame,
    entry.capture,entry.subject⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.receiver
#print axioms JsProof.JSCert.Source.CallTree.empty
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.resume
#print axioms JsProof.JSCert.Source.CallTree.prepend
#print axioms JsProof.JSCert.Source.CallTree.Arguments.enter
