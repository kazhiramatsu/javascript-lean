import JSourceArgumentsKeys

/-! Callee uses the descriptor supplied by the caller continuation and returns the same object. -/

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

def ArgObject.putCallee (o : Object) :=
  o.put (.string ArgObject.callee) Accessor.restricted

def ArgObject.Layout.withCallee (h : ArgObject.Layout st n o) :=
  h.heap.put ArgObject.callee_ok Accessor.restricted

def ArgObject.continueAt (n : Nat) (s : T) :=
  T.node "spec_create_arguments_object_3"
    [ArgObject.addr n,loc 73,.attr Accessor.restricted,normalOut s yes]

theorem ArgObject.continue_eq (p : ptr.val = ArgObject.addr n)
    (ret : result.val = normalOut st.val yes) (state : StateOK st.val) :
    (F.spec_create_arguments_object_3_4 ptr ArgObject.throwing ArgObject.denied result).val =
      ArgObject.continueAt n st.val := by
  change op {} "spec_create_arguments_object_3"
    [ptr.val,ArgObject.throwing.val,ArgObject.denied.val,result.val] = _
  rw [p,ArgObject.throw_eq,ArgObject.denied_eq,ret]
  exact node_eq r675 (Catch.four_ok (pointer_clean _) (by simp [loc,T.ok])
    (by simp [T.ok]) (normal_ok state (.primitive (.boolean true))))

theorem ArgObject.Layout.callee_reply (h : ArgObject.Layout st n o)
    (missing : o.own (.string ArgObject.callee) = none) :
    Response cfg post cx (ArgObject.continueAt n st.val)
      (normalOut h.withCallee.val (ArgObject.addr n)) := by
  have write := h.write (cfg:=cfg) (cx:=cx) ArgObject.callee_ok h.protected missing
  have next : ArgObject.Layout h.withCallee n (ArgObject.putCallee o) :=
    (h.stored ArgObject.callee_ok h.protected).1
  have finish := next.finish (cfg:=cfg) (cx:=cx) (post:=st)
  have defEq := ArgObject.request (n:=n) (ptr:=pointer n) rfl ArgObject.callee_word
    (ArgObject.denied_fields ArgObject.denied_eq)
  have last : ∀ (p : E .t_object_loc) (r : E .t_out), p.val = ArgObject.addr n →
      r.val = normalOut h.withCallee.val yes →
      (F.spec_create_arguments_object_4_2 p r).val =
        .node "spec_create_arguments_object_4" [ArgObject.addr n,normalOut h.withCallee.val yes] := by
    intro p r a b
    change op {} "spec_create_arguments_object_4" [p.val,r.val] = _
    rw [a,b]
    exact node_eq r676 (both_ok (pointer_clean _) (normal_ok next.state (.primitive (.boolean true))))
  let yesOut := F.out_ter_2 h.withCallee F.true_0
  have reply := ArgObject.positive next.state
  have done := Immutable.returned next.state next.live
  have start := ArgObject.continue_eq (n:=n) (ptr:=pointer n) rfl
    (ArgObject.positive h.state) h.state
  refine ⟨⟨_,_,start,done,.red_spec_create_arguments_object_3 yesOut post cx (pointer n)
    ArgObject.throwing ArgObject.denied st F.true_0 _ ((write.iff defEq).mpr reply)
    ((finish.iff (last _ _ rfl reply)).mpr done)⟩,?_⟩
  intro e out run code
  cases at_spec_create_arguments_object_3 run code
    (quiet_normal rfl h.state (.value (.primitive (.boolean true)))) with
  | red_spec_create_arguments_object_3 r _ _ p _ a t b _ first later =>
    obtain ⟨pEq,_,dEq,ret⟩ := Catch.quad (unwrap r675 code).2
    have eq : t = st := ArgObject.recover (bit:=b) ret
    rw [eq] at first later
    have observed := write.force first
      (ArgObject.request pEq ArgObject.callee_word (ArgObject.denied_fields dEq))
    exact finish.force later (last _ _ pEq observed)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.continue_eq
#print axioms JsProof.JSCert.Source.ArgObject.Layout.callee_reply
