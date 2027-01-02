import JSourceArgumentsResume

/-! Invert every post-definition rule. Strict mode always returns to the same lower cursor. -/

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

theorem ArgObject.Inputs.force_resume (h : ArgObject.Inputs names args scope)
    (state : StateOK st.val)
    (rest : Response cfg st cx (ArgObject.loop n j i names args scope) x)
    (run : Execution.Derives cfg (.expr post cx e out))
    (code : e.val = ArgObject.resume n j i names args scope st.val) : out.val = x := by
  cases at_spec_arguments_object_map_3 run code
    (quiet_normal rfl state (.value (.primitive (.boolean true)))) with
  | red_spec_arguments_object_map_3_next _ _ p ns vs env strict m ids k t b _ _ tail
  | red_spec_arguments_object_map_3_cont_next _ _ _ p ns vs env strict m ids k t b _ _ _ tail =>
    obtain ⟨addr,more⟩ := List.cons.inj (unwrap r506 code).2
    obtain ⟨a,v,c,d,map,nil,pos,ret⟩ := eight more
    have namesEq : ns = names := Subtype.ext a
    have argsEq : vs = args := Subtype.ext v
    have envEq : env = scope := Subtype.ext c
    have stateEq : t = st := ArgObject.recover (bit:=b) ret
    rw [namesEq,argsEq,envEq,stateEq] at tail
    exact rest.force tail (h.seek addr map d nil (ArgObject.decrement pos))
  | red_spec_arguments_object_map_3_cont_cont _ _ _ _ _ _ _ strict _ _ _ _ _ _ _ check =>
    have eq := (eight (List.cons.inj (unwrap r506 code).2).2).2.2.2.1
    rw [check.1,false_bit] at eq
    cases eq

theorem ArgObject.Inputs.descend (h : ArgObject.Inputs names args scope)
    (state : StateOK st.val)
    (rest : Response cfg st cx (ArgObject.loop n j i names args scope) x) :
    Response cfg post cx (ArgObject.resume n j i names args scope st.val) x := by
  let k := ByteIndex.integer i
  have index : k.val = .z i := rfl
  have a : (pointer n).val = ArgObject.addr n := rfl
  have b : (pointer j).val = ArgObject.addr j := rfl
  have step := h.seek a b true_bit nil_eq (ArgObject.decrement index)
  have begin := h.resume_eq a b true_bit nil_eq index state (ArgObject.positive state)
  obtain ⟨_,z,_,result,_⟩ := rest.existsRun
  exact ⟨⟨_,_,begin,result,h.advance ((rest.iff step).mpr result)⟩,
    fun run code => h.force_resume state rest run code⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.force_resume
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.descend
