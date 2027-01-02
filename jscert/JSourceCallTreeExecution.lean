import JSourceCallTreeArguments

/-!
The closure is allocated before evaluating its operands. The call runs
from the last operand's final store. No assumption on an already
evaluated vector is needed by the entry theorem.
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

theorem launch (entry : Nested.Entry st cx n x) (b : Pipe.Build st p n)
    (ready : Arguments cfg b.result cx (n+2) args x mid) (count : args.length ≤ 10^10) :
    ∃ post, Invoke.Session cfg cx b (operands args) mid (values x args) post := by
  apply Invoke.start b entry.context entry.capture ready.ordered
  · exact ready.prior.1 _ b.slots.object
  · exact (lengths x args).1.symm ▸ count

theorem finish (entry : Nested.Entry st cx n x) (b : Pipe.Build st p n)
    (ready : Arguments cfg b.result cx (n+2) args x mid)
    (name : Invariant.Name (Binding.origin p.text).val)
    (session : Invoke.Session cfg cx b (operands args) mid (values x args) after) :
    Evaluated cfg st cx n (.call p args) x after := by
  have frame := session.called.footprint ready.counter
  have called : Pipeline.Prior mid.val after.val :=
    ⟨fun _ live => session.read live,fun _ bound => frame.environment bound⟩
  have created : Pipeline.Prior st.val b.result.val :=
    ⟨fun _ live => b.unchanged live,fun _ _ => by rw [b.keeps.environments]⟩
  have during := prior_trans ready.prior ready.ordered.frame called
  refine ⟨entry,session.evaluation name,session.response,?_,prior_trans created b.keeps.later during,?_⟩
  · rw [call_end]
    exact frame.final
  · intro a hit
    rw [sites] at hit
    rcases List.mem_append.mp hit with child|outer
    · exact inherited ready.records called a child
    · obtain rfl := List.mem_singleton.mp outer
      have body : Pipe.Body b.result.val (WithStmt.pointer n) p := b.slots
      exact ⟨body.preserve during.1,frame.contents,frame.args,frame.parameter⟩

theorem execute_all (cfg : Input) (cx : Ctx) (x : Flow.Val) :
    (∀ q, Valid q → ∀ st n, Nested.Entry st cx n x → ∃ post, Evaluated cfg st cx n q x post) ∧
    (∀ args, AllValid args → ∀ st n, Nested.Entry st cx n x → ∃ post, Arguments cfg st cx n args x post) := by
  refine mutual_induction ?_ ?_ ?_ ?_
  · exact fun _ _ _ entry => ⟨_,receiver cfg entry⟩
  · intro p args ih ok st n entry
    obtain ⟨name,count,valid⟩ := ok
    obtain ⟨b⟩ := Pipe.create entry.basis entry.counter p
    obtain ⟨mid,ready⟩ := ih valid _ _ (entry.inside b)
    obtain ⟨post,session⟩ := launch entry b ready count
    exact ⟨post,finish entry b ready name session⟩
  · exact fun _ _ _ entry => ⟨_,empty cfg entry⟩
  · intro q args first rest ok st n entry
    obtain ⟨head,tail⟩ := ok
    obtain ⟨mid,one⟩ := first head _ _ entry
    obtain ⟨post,more⟩ := rest tail _ _ one.resume
    exact ⟨post,prepend one more⟩

theorem evaluate (cfg : Input) (entry : Nested.Entry st cx n x) (ok : Valid q) :
    ∃ post, Evaluated cfg st cx n q x post :=
  (execute_all cfg cx x).1 _ ok _ _ entry

theorem evaluateArgs (cfg : Input) (entry : Nested.Entry st cx n x) (ok : AllValid args) :
    ∃ post, Arguments cfg st cx n args x post :=
  (execute_all cfg cx x).2 _ ok _ _ entry

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.launch
#print axioms JsProof.JSCert.Source.CallTree.finish
#print axioms JsProof.JSCert.Source.CallTree.execute_all
#print axioms JsProof.JSCert.Source.CallTree.evaluate
#print axioms JsProof.JSCert.Source.CallTree.evaluateArgs
