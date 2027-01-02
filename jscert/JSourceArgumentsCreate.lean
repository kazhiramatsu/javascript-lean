import JSourceArgumentsAssemble

/-! Discharge the allocation premise of the immutable binding proof by deriving every constructor stage. -/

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

def ArgObject.create (fn : E .t_object_loc) (names : E (.seq .t_string))
    (args : E (.seq .t_value)) (scope : E (.seq .t_env_loc)) :=
  T.node "spec_create_arguments_object" [fn.val,names.val,args.val,scope.val,yes]

theorem ArgObject.Inputs.create_eq (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) :
    (F.spec_create_arguments_object_5 fn names args scope F.true_0).val =
      ArgObject.create fn names args scope := by
  change op {} "spec_create_arguments_object" [fn.val,names.val,args.val,scope.val,F.true_0.val] = _
  rw [true_bit]
  exact node_eq r672 (Catch.five_ok ok h.formal h.actual h.environment yes_clean)

theorem ArgObject.Inputs.create_reply (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) (alloc : ArgObject.Begin st.val n)
    (actual : args.val = Formal.argv vs)
    (next : Response cfg alloc.store cx
      (ArgObject.prepare fn names args scope n (alloc.withSize vs.length).val) x) :
    Response cfg st cx (ArgObject.create fn names args scope) x := by
  obtain ⟨sized,_,size⟩ := alloc.length (cfg:=cfg) (cx:=cx) vs.length
  have length : args.val.args.length = vs.length := by
    rw [actual]
    simp [Formal.argv,ls,T.args]
  have defEq := ArgObject.size_spec (n:=n) h.actual
  rw [length] at defEq
  have ret := ArgObject.positive sized.state
  have place : (pointer n).val = ArgObject.addr n := rfl
  have input := h.prepare_eq ok place true_bit sized.state ret
  obtain ⟨_,z,_,result,_⟩ := next.existsRun
  refine ⟨⟨_,_,h.create_eq ok,result,
    .red_spec_create_arguments_object ArgObject.raw (pointer n) alloc.store (ArgObject.measured args)
      (F.out_ter_2 (alloc.withSize vs.length) F.true_0) st cx fn names args scope F.true_0 z
      rfl (alloc.allocate.mpr ⟨rfl,rfl⟩) rfl ((size.iff defEq).mpr ret)
      ((next.iff input).mpr result)⟩,?_⟩
  intro e out run code
  cases at_spec_create_arguments_object run code (quiet rfl) with
  | red_spec_create_arguments_object obj ptr after attr r _ _ f ns raw env strict _ make mem
      attributes first later =>
    obtain ⟨fEq,a,b,c,mode⟩ := Catch.quint (unwrap r672 code).2
    have fnEq : f = fn := Subtype.ext fEq
    have namesEq : ns = names := Subtype.ext a
    have argsEq : raw = args := Subtype.ext b
    have envEq : env = scope := Subtype.ext c
    have created : obj = ArgObject.raw := make
    rw [created] at mem
    obtain ⟨pEq,sEq⟩ := alloc.allocate.mp mem
    rw [argsEq] at attributes
    have dEq : attr = ArgObject.measured args := attributes
    rw [sEq,pEq,dEq] at first
    rw [sEq,pEq,fnEq,namesEq,argsEq,envEq] at later
    exact next.force later (h.prepare_eq ok place mode sized.state (size.force first defEq))

theorem ArgObject.Inputs.created (h : ArgObject.Inputs names args scope)
    (ok : fn.val.ok = true) (alloc : ArgObject.Begin st.val n)
    (live : Formal.Values st.val vs) (actual : args.val = Formal.argv vs)
    (formatted : ArgObject.Formats vs.length) :
    ∃ post : E .t_state, ArgObject.Layout post n (ArgObject.complete vs) ∧
      Immutable.Keeps st post ∧ Response cfg st cx (ArgObject.create fn names args scope)
        (normalOut post.val (ArgObject.addr n)) := by
  obtain ⟨sized,keep,_⟩ := alloc.length (cfg:=cfg) (cx:=cx) vs.length
  obtain ⟨after,layout,frames,result⟩ :=
    h.prepare (post:=alloc.store) (cfg:=cfg) (cx:=cx) ok sized
      (live.later keep.later) actual formatted
  exact ⟨after,layout,keep.trans frames,h.create_reply ok alloc actual result⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Inputs.create_eq
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.create_reply
#print axioms JsProof.JSCert.Source.ArgObject.Inputs.created
