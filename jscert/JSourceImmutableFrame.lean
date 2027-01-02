import JSourceImmutableBinding

/-! The parsed parameter slot remains visible after allocating and installing arguments. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

variable {vs : List Flow.Val} {outer : List T} {src : String} {cmds : List Param.Command}

def Immutable.singleton (v : Flow.Val) := Local.table nilV GuardInput.key false (.val v)

theorem Immutable.distinct : GuardInput.key ≠ units arguments := by
  intro eq
  have no : (GuardInput.key == units arguments) = false := by decide +kernel
  exact Bool.noConfusion (((T.beq_iff _ _).mpr eq).symm.trans no)

theorem Immutable.absent (v : Flow.Val) :
    getKey (Immutable.singleton v) (units arguments) = Concrete.absent := by
  exact getKey_other (m:=nilV) (by exact List.nodup_nil) (Ne.symm Immutable.distinct) _ _

structure Immutable.Keeps (st post : E .t_state) : Prop where
  sound : StateOK post.val
  later : Later st.val post.val
  environments : post.val.atN 1 = st.val.atN 1

theorem Immutable.Keeps.cell (h : Immutable.Keeps st post)
    (cell : Cell st.val l d k free x) : Cell post.val l d k free x :=
  ⟨⟨h.sound,by rw [h.environments,cell.hit]⟩,cell.value_at⟩

theorem Immutable.Factory.enter (make : Immutable.Factory cfg st cx fn names args post n)
    (keep : Immutable.Keeps st post) (context : Typed.Invariant.Context st.val cx.val)
    (strict : cx.val.atN 3 = Concrete.flag true) (first : (cx.val.atN 0).args = l :: outer)
    (cell : Cell st.val l (Immutable.singleton v) GuardInput.key false (.val v)) :
    ∃ ready : E .t_state, Response cfg st cx
        (.node "spec_binding_inst_arg_obj" [fn.val,names.val,args.val,l,yes])
        (normalOut ready.val emptyRV) ∧
      Param.Slot ready cx v ∧ ready.val.atN 0 = post.val.atN 0 ∧
      getKey ((getKey (ready.val.atN 1) l).atN 0) (units arguments) =
        pair Immutable.fixed (Typed.Total.Heap.address n) := by
  have carried := keep.cell cell
  have fresh := Immutable.absent v
  have recd := carried.toRecord
  have growth := (recd.edited (units arguments) Immutable.fixed (Typed.Total.Heap.address n)).later
  have retained := (Immutable.retained carried arguments_name Immutable.distinct make.object).2
  have hit := (Immutable.final recd arguments_name make.object).hit
  refine ⟨Immutable.frozen recd arguments_name make.object,make.bind recd fresh,
    ⟨(context.later keep.later).later growth,strict,_,_,_,first,retained⟩,
    (recd.edited (units arguments) Immutable.fixed (Typed.Total.Heap.address n)).objects,?_⟩
  rw [hit]
  exact getKey_put _ _ _ _

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.distinct
#print axioms JsProof.JSCert.Source.Immutable.absent
#print axioms JsProof.JSCert.Source.Immutable.Keeps.cell
#print axioms JsProof.JSCert.Source.Immutable.Factory.enter
