import JSourceArgumentsIterate

/-! Compose the indexed sweep and the two restricted accessors in the post-length continuation. -/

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

def ArgObject.prepare (fn : E .t_object_loc) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) (n : Nat) (s : T) :=
  T.node "spec_create_arguments_object_1"
    [fn.val,names.val,args.val,scope.val,yes,ArgObject.addr n,normalOut s yes]

theorem ArgObject.Inputs.prepare_eq (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) (p : ptr.val = ArgObject.addr n)
    (strict : bit.val = yes) (state : StateOK st.val) (ret : result.val = normalOut st.val yes) :
    (F.spec_create_arguments_object_1_7 fn names args scope bit ptr result).val =
      ArgObject.prepare fn names args scope n st.val := by
  change op {} "spec_create_arguments_object_1"
    [fn.val,names.val,args.val,scope.val,bit.val,ptr.val,result.val] = _
  rw [p,strict,ret]
  apply node_eq r673
  simp only [List.all_cons,List.all_nil]
  rw [show (ArgObject.addr n).ok = true from pointer_clean n,
    show (normalOut st.val yes).ok = true from normal_ok state (.primitive (.boolean true)),
    ok,h.formal,h.actual,h.environment,yes_clean]
  rfl

theorem ArgObject.Inputs.prepare_reply (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) (state : StateOK st.val)
    (mapping : Response cfg st cx (ArgObject.mapping n names args scope)
      (normalOut mid.val emptyRV))
    (layout : ArgObject.Layout mid n (ArgObject.indexed vs)) :
    Response cfg post cx (ArgObject.prepare fn names args scope n st.val)
      (normalOut layout.final.val (ArgObject.addr n)) := by
  obtain ⟨_,caller,callee⟩ := ArgObject.visible vs
  have finish := layout.lock_reply (cfg:=cfg) (cx:=cx) (post:=st) ok caller callee
  have addr : (pointer n).val = ArgObject.addr n := rfl
  have start := h.prepare_eq ok addr true_bit state (ArgObject.positive state)
  have enter := h.mapping_eq addr true_bit
  have void : (F.out_void_1 mid).val = normalOut mid.val emptyRV := Catch.void_eq layout.state
  have lock := ArgObject.lock_eq ok layout.state true_bit addr void
  have last := layout.final_state.1
  have done := Immutable.returned last.state last.live
  refine ⟨⟨_,_,start,done,.red_spec_create_arguments_object_1 (F.out_void_1 mid) post cx fn names
    args scope F.true_0 (pointer n) st F.true_0 _ ((mapping.iff enter).mpr void)
    ((finish.iff lock).mpr done)⟩,?_⟩
  intro e out run code
  cases at_spec_create_arguments_object_1 run code
    (quiet_normal rfl state (.value (.primitive (.boolean true)))) with
  | red_spec_create_arguments_object_1 r _ _ f ns vs env strict p t b _ first later =>
    obtain ⟨fEq,a1,a2,a3,mode,addr,ret⟩ := seven (unwrap r673 code).2
    have fnEq : f = fn := Subtype.ext fEq
    have namesEq : ns = names := Subtype.ext a1
    have argsEq : vs = args := Subtype.ext a2
    have envEq : env = scope := Subtype.ext a3
    have stateEq : t = st := ArgObject.recover (bit:=b) ret
    rw [stateEq,namesEq,argsEq,envEq] at first
    rw [stateEq,fnEq] at later
    have reply := mapping.force first (h.mapping_eq addr mode)
    exact finish.force later (ArgObject.lock_eq ok layout.state mode addr reply)

def ArgObject.complete (vs : List Flow.Val) := ArgObject.locked (ArgObject.indexed vs)

theorem ArgObject.Inputs.prepare (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) (layout : ArgObject.Layout st n (ArgObject.sized vs.length))
    (live : Formal.Values st.val vs)
    (actual : args.val = Formal.argv vs) (formatted : ArgObject.Formats vs.length) :
    ∃ after : E .t_state, ArgObject.Layout after n (ArgObject.complete vs) ∧
      Immutable.Keeps st after ∧ Response cfg post cx (ArgObject.prepare fn names args scope n st.val)
        (normalOut after.val (ArgObject.addr n)) := by
  obtain ⟨_,indexed,keep,response⟩ := h.mapped (cfg:=cfg) (cx:=cx) layout live actual formatted
  exact ⟨_,indexed.final_state.1,keep.trans indexed.final_state.2,
    h.prepare_reply ok layout.state response indexed⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.prepare_eq
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.prepare_reply
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.prepare
