import JSourceFormalAssign
import JPreservationSwitchDefaultFields
import JPreservationLocalPath

/-! A single parameter can be fresh or already present. Only the first path creates a cell. -/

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

variable {bit : Bool} {name : T}

structure Formal.Setup (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l k x : T) (strict bit : Bool) (mid post : E .t_state) : Prop where
  place : Place st.val l k
  value : Typed.Invariant.Value st.val x
  asked : Asked cfg st cx l k bit
  present : bit = true → mid = st
  create : bit = false → Response cfg st cx
    (.node "spec_env_record_create_mutable_binding" [l,k,absent]) (normalOut mid.val emptyRV)
  set : Formal.Write cfg mid cx l k x strict post

theorem Formal.Setup.resume (h : Formal.Setup cfg st cx l k x strict bit mid post)
    (noNames : xs.args = []) (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_formal_params_2"
      [rest,l,k,xs,Concrete.flag strict,x,normalOut mid.val emptyRV]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_binding_inst_formal_params_2 run code (quiet_normal rfl h.set.place.state .empty) with
  | red_spec_binding_inst_formal_params_2 _ made _ ys ptr nm names mode arg _ tail =>
    obtain ⟨argsEq,locEq,keyEq,keysEq,strictEq,valueEq,void⟩ := seven (unwrap r526 code).2
    have same : made = mid := Subtype.ext (Catch.void_input void)
    rw [same] at tail
    have ok := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at ok
    apply h.set.force noNames tail (rest:=ys.val)
    change op {} _ [ys.val,ptr.val,nm.val,names.val,mode.val,arg.val] = _
    rw [locEq,keyEq,keysEq,strictEq,valueEq]
    exact node_eq r527 (Switch.Defaults.six ok.1 h.place.live_key h.place.name.clean
      (keysEq ▸ ok.2.2.2.1) (Branch.boolean_clean _) h.value.clean)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Setup.resume
