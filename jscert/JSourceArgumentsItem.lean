import JSourceArgumentsIndex

/-! One strict loop iteration reads the unique actual value, writes it at its decimal key and consumes the result. -/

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

theorem ArgObject.Inputs.item (h : ArgObject.Inputs names args scope)
    (state : StateOK mid.val) (live : Typed.Invariant.Value st.val (.val v))
    (hit : args.val.args[i]? = some (.val v))
    (written : text (numberString (.ofNat i)) = units (ByteIndex.digits i))
    (write : Response cfg st cx (ArgObject.define n (ByteIndex.digits i) (.fresh v))
      (normalOut mid.val yes))
    (next : Response cfg mid cx (ArgObject.loop n j i names args scope) x) :
    Response cfg st cx (ArgObject.loop n j (i+1) names args scope) x := by
  let k := ByteIndex.integer i
  let y : E .t_value := ⟨_,live.typed⟩
  have pos : k.val = .z i := rfl
  have val : y.val = .val v := rfl
  have select : holds (F.ZNth_3 k args y) :=
    (ArgObject.selection pos).mpr ⟨h.actual,live.clean,hit⟩
  have resume := h.descend (post:=st) state next
  have a : (pointer n).val = ArgObject.addr n := rfl
  have b : (pointer j).val = ArgObject.addr j := rfl
  have code := h.seek a b true_bit nil_eq (pos.trans (ArgObject.successor i).symm)
  have defEq := ArgObject.index_request pos val a written
  have ret := ArgObject.positive state
  have cont := h.resume_eq a b true_bit nil_eq pos state ret
  obtain ⟨_,z,_,result,_⟩ := next.existsRun
  refine ⟨⟨_,_,code,result,
    .red_spec_arguments_object_map_2_positive (F.attributes_data_intro_all_true_1 y)
      (F.out_ter_2 mid F.true_0) st cx (pointer n) names args scope F.true_0 (pointer j) F.nil_0
      k y z select rfl ((write.iff defEq).mpr ret) ((resume.iff cont).mpr result)⟩,?_⟩
  intro e out run input
  cases at_spec_arguments_object_map_2 run input (quiet rfl) with
  | red_spec_arguments_object_map_2_negative _ _ _ _ _ _ _ _ _ cursor _ guard =>
    obtain ⟨_,_,_,_,_,_,_,p⟩ := eight (unwrap r505 input).2
    exact False.elim (Nat.succ_ne_zero i ((ArgObject.negative (cursor:=cursor) p).mp guard))
  | red_spec_arguments_object_map_2_positive attr reply _ _ p ns vs env strict m ids cursor given
      _ found attrs first later =>
    obtain ⟨addr,a1,a2,a3,mode,map,nil,position⟩ := eight (unwrap r505 input).2
    have namesEq : ns = names := Subtype.ext a1
    have argsEq : vs = args := Subtype.ext a2
    have envEq : env = scope := Subtype.ext a3
    have here : cursor.val = .z i := position.trans (ArgObject.successor _)
    rw [argsEq] at found
    have valEq : given.val = .val v := Option.some.inj
      (((ArgObject.selection here).mp found).2.2.symm.trans hit)
    rw [attrs] at first
    have ok := write.force first (ArgObject.index_request here valEq addr written)
    rw [namesEq,argsEq,envEq] at later
    exact resume.force later (h.resume_eq addr map mode nil here state ok)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.item
