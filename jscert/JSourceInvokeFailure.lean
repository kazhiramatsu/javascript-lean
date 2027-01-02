import JSourceInvokePlain

/-! Run k successful object expressions, followed by a nested call
with a non-callable callee and count successful operands of its own.
The same exception and post-state work for every unevaluated suffix. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {k count : Nat} {b : Creation.Build st scope cmds source n}

def failing (k count : Nat) (rest : List (E .t_expr)) :=
  literals k ++ plain (literals count) :: rest

def allocatedCount (k count : Nat) := k + (count + 1)

structure Failure (cfg : Input) (cx : Ctx)
    {st : St} {scope : Local.Path} {cmds : List Param.Command} {source : E .t_string}
    {n : Nat} (b : Creation.Build st scope cmds source n)
    (k count : Nat) (post : St) : Prop where
  context : Typed.Invariant.Context st.val cx.val
  capture : F.execution_ctx_lexical_env_1 cx = scope
  state : StateOK post.val
  effects : Batch b.result (n+2) (allocatedCount k count) post
  failed : ∀ rest, (tree rest).ok = true →
    Interrupted cfg cx b.result (failing k count rest) (TypeErrorBox.thrown state effects.next)

theorem batch_exact (context : Typed.Invariant.Context st.val cx.val)
    (counter : Allocation st.val n)
    (ordered : Ordered cfg cx st (literals k) post vs) : Batch st n k post := by
  obtain ⟨_,all,batch⟩ := allocate ordered.initial counter context cfg k
  exact (ordered.unique all).1 ▸ batch

theorem literals_append (k count : Nat) :
    literals k ++ WithStmt.literal :: literals count = literals (allocatedCount k count) := by
  unfold literals allocatedCount
  induction k with
  | zero => rw [Nat.zero_add,List.replicate_succ]; rfl
  | succ k ih =>
    rw [Nat.succ_add,List.replicate_succ,List.cons_append,List.replicate_succ (n := k + (count+1)),ih]

theorem failure (b : Creation.Build st scope cmds source n)
    (context : Typed.Invariant.Context st.val cx.val)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (cfg : Input) (k count : Nat) :
    ∃ post, Failure cfg cx b k count post := by
  have current := context.later b.keeps.later
  obtain ⟨mid,before,earlier⟩ := allocate b.function.state b.nextIndex current cfg k
  let head : WithStmt.Prepared mid.val (n+2+k) := ⟨before.final,earlier.next⟩
  have inner := current.later before.frame
  have fresh := (head.alloc.object_alloc WithStmt.shape).2.1
  obtain ⟨post,args,read⟩ := allocate (st := head.store) head.final fresh (inner.later head.later) cfg count
  have still := (read.old _ ((head.final.domain _).mp head.live)).trans head.read
  have all := before.append (.cons (literal head inner) args)
  rw [literals_append] at all
  have combined := batch_exact current b.nextIndex all
  have counter : Allocation post.val (n+2+allocatedCount k count) := combined.next
  have bad := plain_denied head inner args still counter
  exact ⟨post,context,capture,args.final,combined,fun _ clean => before.interrupt bad clean⟩

theorem Failure.stops (h : Failure cfg cx b k count post) (clean : (tree rest).ok = true) :
    Stops cfg st cx (immediate cmds source (failing k count rest))
      (TypeErrorBox.thrown h.state h.effects.next) :=
  stopped b h.context h.capture (h.failed rest clean)

theorem Failure.iff (h : Failure cfg cx b k count post) (clean : (tree rest).ok = true) :
    Execution.Derives cfg (.expr st cx (immediate cmds source (failing k count rest)) out) ↔
      out.val = done (TypeErrorBox.outHeap post (n+2+allocatedCount k count))
        (result "throw" (ArgObject.addr (n+2+allocatedCount k count))) := by
  have eq := TypeErrorBox.abrupt h.state h.effects.next
  exact (abort b h.context h.capture (h.failed rest clean)).trans
    ⟨fun same => same.symm ▸ eq,fun value => Subtype.ext (value.trans eq.symm)⟩

theorem Failure.independent (h : Failure cfg cx b k count post)
    (left : (tree es).ok = true) (right : (tree rest).ok = true) :
    Execution.Derives cfg (.expr st cx (immediate cmds source (failing k count es)) out) ↔
    Execution.Derives cfg (.expr st cx (immediate cmds source (failing k count rest)) out) :=
  (h.iff left).trans (h.iff right).symm

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.batch_exact
#print axioms JsProof.JSCert.Source.Invoke.literals_append
#print axioms JsProof.JSCert.Source.Invoke.failure
#print axioms JsProof.JSCert.Source.Invoke.Failure.stops
#print axioms JsProof.JSCert.Source.Invoke.Failure.iff
#print axioms JsProof.JSCert.Source.Invoke.Failure.independent
