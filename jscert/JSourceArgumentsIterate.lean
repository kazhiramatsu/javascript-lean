import JSourceArgumentsMap

/-! Start precisely one position below the actual length and pass the newly allocated map to the loop. -/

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

theorem ArgObject.Inputs.initial_index (h : ArgObject.Inputs names args scope)
    (actual : args.val = Formal.argv vs) :
    (F.sym43 (F.length_1 args) F.sym45).val = ArgObject.index vs.length := by
  apply ArgObject.decrement
  have size : (F.length_1 args).val = .z args.val.args.length :=
    compute_eq r305 (single_ok h.actual) rfl
  rw [size,actual]
  simp [Formal.argv,ls,T.args]

theorem ArgObject.Inputs.begin_reply (h : ArgObject.Inputs names args scope)
    (alloc : WithStmt.Prepared st.val j) (actual : args.val = Formal.argv vs)
    (step : Response cfg alloc.store cx (ArgObject.loop n j vs.length names args scope) x) :
    Response cfg st cx (ArgObject.beginMap n j names args scope alloc.store.val) x := by
  have start := h.start_eq (n:=n) (ptr:=pointer n) rfl true_bit alloc
  have input := h.seek (n:=n) (j:=j) (ptr:=pointer n) (mapPtr:=pointer j) rfl rfl
    true_bit nil_eq (h.initial_index actual)
  obtain ⟨_,z,_,value,_⟩ := step.existsRun
  refine ⟨⟨_,_,start,value,.red_spec_arguments_object_map_1 alloc.store st cx (pointer n) names
    args scope F.true_0 (pointer j) z ((step.iff input).mpr value)⟩,?_⟩
  intro e out run code
  cases at_spec_arguments_object_map_1 run code
    (quiet_normal rfl alloc.final (.value alloc.value)) with
  | red_spec_arguments_object_map_1 t _ _ p ns vs env bit m _ child =>
    obtain ⟨pEq,a,b,c,d,ret⟩ := six (unwrap r504 code).2
    have namesEq : ns = names := Subtype.ext a
    have argsEq : vs = args := Subtype.ext b
    have envEq : env = scope := Subtype.ext c
    obtain ⟨postEq,ptrEq⟩ := WithStmt.read_out ret
    have mEq : m = pointer j := Subtype.ext (WithStmt.read_as r1015 rfl ptrEq)
    have stateEq : t = alloc.store := Subtype.ext postEq
    rw [namesEq,argsEq,envEq,mEq,stateEq] at child
    exact step.force child (h.seek pEq rfl d nil_eq (h.initial_index actual))

theorem ArgObject.Inputs.map_reply (h : ArgObject.Inputs names args scope)
    (alloc : WithStmt.Prepared st.val j) (actual : args.val = Formal.argv vs)
    (step : Response cfg alloc.store cx (ArgObject.loop n j vs.length names args scope) x) :
    Response cfg st cx (ArgObject.mapping n names args scope) x := by
  have reply := h.begin_reply alloc actual step
  have request := h.mapping_eq (n:=n) (ptr:=pointer n) rfl true_bit
  have next := h.start_eq (n:=n) (ptr:=pointer n) rfl true_bit alloc
  obtain ⟨_,z,_,value,_⟩ := step.existsRun
  refine ⟨⟨_,_,request,value,.red_spec_arguments_object_map alloc.out st cx (pointer n)
    names args scope F.true_0 z alloc.create ((reply.iff next).mpr value)⟩,?_⟩
  intro e out run code
  cases at_spec_arguments_object_map run code (quiet rfl) with
  | red_spec_arguments_object_map r _ _ p ns vs env bit _ introMap child =>
    obtain ⟨pEq,a,b,c,d⟩ := Catch.quint (unwrap r503 code).2
    have namesEq : ns = names := Subtype.ext a
    have argsEq : vs = args := Subtype.ext b
    have envEq : env = scope := Subtype.ext c
    rw [namesEq,argsEq,envEq,alloc.constructed introMap WithStmt.constructor_eq] at child
    exact reply.force child (h.start_eq pEq d alloc)

theorem ArgObject.Inputs.mapped (h : ArgObject.Inputs names args scope)
    (layout : ArgObject.Layout st n (ArgObject.sized vs.length)) (live : Formal.Values st.val vs)
    (actual : args.val = Formal.argv vs) (formatted : ArgObject.Formats vs.length) :
    ∃ post : E .t_state, ArgObject.Layout post n (ArgObject.indexed vs) ∧
      Immutable.Keeps st post ∧ Response cfg st cx (ArgObject.mapping n names args scope)
        (normalOut post.val emptyRV) := by
  obtain ⟨j,alloc⟩ := layout.state.allocation
  have create : WithStmt.Prepared st.val j := ⟨layout.state,alloc⟩
  obtain ⟨_,initial,keep⟩ := layout.mapping create
  obtain ⟨post,ready,later,run⟩ := h.sweep (cfg:=cfg) (cx:=cx) (j:=j) initial
    (live.later keep.later) actual (Nat.le_refl _) formatted (ArgObject.sized_free _)
  exact ⟨post,ready,keep.trans later,h.map_reply create actual run⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.initial_index
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.begin_reply
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.map_reply
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.mapped
