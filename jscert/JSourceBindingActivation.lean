import JSourceBindingFrame

/-!
An activation keeps the initial allocation counter and the three concrete
snapshots.  The first is the result of parameter binding, the second follows
spec_create_arguments_object and the third is the function-body entry.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {post : St} {n : Nat}

def cells (vs : List Flow.Val) (n : Nat) :=
  Immutable.ready (Immutable.singleton (GuardInput.actual vs)) (units arguments) (ArgObject.addr n)

structure Activation (cfg : Input) (st : St) (cx : Ctx) (fn : E .t_object_loc) (code : E .t_prog)
    (l : T) (vs : List Flow.Val) (n : Nat) (mid post ready : St) : Prop where
  initial : Frame st cx l
  phases : Phases cfg st cx fn.val code.val l vs mid ready
  counter : Allocation st.val n
  first : mid.val = storeValue st.val l nilV GuardInput.key false (.val (GuardInput.actual vs))
  factory : Immutable.Factory cfg mid cx fn ArgObject.formal phases.actual.terms post n
  keeps : Immutable.Keeps mid post
  layout : ArgObject.Layout post n (ArgObject.complete vs)
  finish : ready.val = Local.set post.val l (Immutable.singleton (GuardInput.actual vs))
    (units arguments) Immutable.fixed (ArgObject.addr n)
  change : Edited post.val ready.val l (envDecl (cells vs n))
  frame : Param.Slot ready cx (GuardInput.actual vs)

theorem Activation.contents (h : Activation cfg st cx fn code l vs n mid post ready) :
    ArgObject.Contents ready.val n vs :=
  h.layout.contents.edited h.change

theorem Activation.lookup (h : Activation cfg st cx fn code l vs n mid post ready) :
    getKey ((getKey (ready.val.atN 1) l).atN 0) (units arguments) =
      pair Immutable.fixed (ArgObject.addr n) := by
  rw [h.change.written]
  exact getKey_put _ _ _ _

theorem Activation.creation (h : Activation cfg st cx fn code l vs n mid post ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr mid cx
      (F.spec_create_arguments_object_5 fn ArgObject.formal args
        (F.execution_ctx_variable_env_1 cx) F.true_0) out) ↔
      out = F.out_ter_2 post (WithStmt.pointer n) := by
  have tree : (F.spec_create_arguments_object_5 fn ArgObject.formal args
      (F.execution_ctx_variable_env_1 cx) F.true_0).val =
      ArgObject.create fn ArgObject.formal h.phases.actual.terms (F.execution_ctx_variable_env_1 cx) := by
    change op {} "spec_create_arguments_object" [fn.val,ArgObject.formal.val,args.val,
      (F.execution_ctx_variable_env_1 cx).val,F.true_0.val] = _
    rw [show args.val = h.phases.actual.terms.val from values,true_bit]
    exact node_eq r672 (Catch.five_ok h.factory.receiver h.factory.formal
      h.factory.values h.factory.scope yes_clean)
  rw [h.factory.creates.iff tree]
  have exactOut := Immutable.returned (st := post) (n := n) h.keeps.sound h.factory.object
  exact ⟨fun eq => Subtype.ext (eq.trans exactOut.symm),fun eq => eq.symm ▸ exactOut⟩

theorem Activation.exact (h : Activation cfg st cx fn code l vs n mid post ready)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st cx (invoke fn code args) out) ↔
      out = F.out_void_1 ready :=
  h.phases.exact values

theorem Activation.environments (h : Activation cfg st cx fn code l vs n mid post ready) :
    ready.val.atN 1 = putKey (st.val.atN 1) l (envDecl (cells vs n)) := by
  rw [h.change.environments,h.keeps.environments,h.first]
  have prior := h.initial.record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))
  unfold storeValue
  rw [prior.environments,Catch.put_twice]

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Activation.contents
#print axioms JsProof.JSCert.Source.Binding.Activation.lookup
#print axioms JsProof.JSCert.Source.Binding.Activation.creation
#print axioms JsProof.JSCert.Source.Binding.Activation.exact
#print axioms JsProof.JSCert.Source.Binding.Activation.environments
