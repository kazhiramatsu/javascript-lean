import JSourceArgumentsObserve

/-! Build the constructor witness from the actual context and a singleton parameter list. -/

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

open Objects (Descriptor Object)
open Script.Global (text_clean atom_clean)
variable {o : Object} {desc : Descriptor} {word : Values.Text}
  {ptr : E .t_object_loc} {fail : E .t_bool} {fields : E .t_descriptor}
  {scope : E (.seq .t_env_loc)} {vs : List Flow.Val} {s t : T}

open Erasure (Payload payload_literal)

variable {attr : E .t_attributes} {result : E .t_out} {bit : E .t_bool}

open Script.Global (eight)
variable {i j count : Nat} {cursor : E .t_int} {aliases : E (.seq .t_string)}
  {aType : Ty} {seq : E (.seq aType)} {element : E aType}

variable {mapPtr : E .t_object_loc} {sub : E (.seq .t_string)}
  {given : E (.seq .t_value)} {chain : E (.seq .t_env_loc)}

theorem ArgObject.scope_ok (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) :
    (F.execution_ctx_variable_env_1 cx).val.ok = true := by
  have eq : (F.execution_ctx_variable_env_1 cx).val = cx.val.atN 1 :=
    compute_eq r191 (single_ok (context.clean state)) rfl
  rw [eq]
  generalize cx.val = c at context ⊢
  cases context with
  | mk _ _ vars => exact vars.clean state

def ArgObject.formal := F.sym47 Param.key F.nil_0

theorem ArgObject.formal_eq : ArgObject.formal.val = ls [GuardInput.key] := by
  change op {} "::" [GuardInput.key,(@F.nil_0 .t_string).val] = _
  rw [nil_eq]
  exact compute_eq r47 (both_ok GuardInput.name.clean Catch.nil_ok) rfl

theorem ArgObject.inputs (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (live : Formal.Values st.val vs) :
    ArgObject.Inputs ArgObject.formal live.terms (F.execution_ctx_variable_env_1 cx) := by
  refine ⟨?_,live.list.2,ArgObject.scope_ok state context,?_⟩
  · rw [ArgObject.formal_eq]
    simp only [ls,T.ok]
    exact single_ok GuardInput.name.clean
  · rw [ArgObject.formal_eq]
    intro i lt
    change i < 1 at lt
    have eq : i = 0 := by omega
    exact ⟨Param.key,by rw [eq]; rfl⟩

theorem ArgObject.factory (cfg : Input) (ok : fn.val.ok = true)
    (state : StateOK st.val) (context : Typed.Invariant.Context st.val cx.val)
    (thrower : LiveAccessor st.val (some 73))
    (live : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) :
    ∃ post n, Immutable.Factory cfg st cx fn ArgObject.formal live.terms post n ∧
      Immutable.Keeps st post ∧ ArgObject.Contents post.val n vs := by
  obtain ⟨n,a⟩ := state.allocation
  have begin : ArgObject.Begin st.val n := ⟨state,a,thrower⟩
  have inputs := ArgObject.inputs state context live
  obtain ⟨post,layout,keep,reply⟩ := inputs.created (cfg:=cfg) (cx:=cx) ok begin live rfl formatted
  exact ⟨post,n,⟨ok,inputs.formal,inputs.actual,inputs.environment,layout.live,reply⟩,keep,
    layout.contents⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.scope_ok
#print axioms JsProof.JSCert.Source.ArgObject.formal_eq
#print axioms JsProof.JSCert.Source.ArgObject.inputs
#print axioms JsProof.JSCert.Source.ArgObject.factory
