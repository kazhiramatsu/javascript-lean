import JSourceArgumentsCallee

/-! The strict branch installs caller and callee, preserves every other own property and returns the receiver. -/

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

def ArgObject.putCaller (o : Object) :=
  o.put (.string ArgObject.caller) Accessor.restricted

def ArgObject.locked (o : Object) := ArgObject.putCallee (ArgObject.putCaller o)

def ArgObject.Layout.withCaller (h : ArgObject.Layout st n o) :=
  h.heap.put ArgObject.caller_ok Accessor.restricted

theorem ArgObject.Layout.caller_set (h : ArgObject.Layout st n o) :
    ArgObject.Layout h.withCaller n (ArgObject.putCaller o) :=
  (h.stored ArgObject.caller_ok h.protected).1

def ArgObject.Layout.final (h : ArgObject.Layout st n o) := h.caller_set.withCallee

theorem ArgObject.Layout.final_state (h : ArgObject.Layout st n o) :
    ArgObject.Layout h.final n (ArgObject.locked o) ∧ Immutable.Keeps st h.final := by
  have first := (h.stored ArgObject.caller_ok h.protected).2
  have second := h.caller_set.stored ArgObject.callee_ok h.caller_set.protected
  exact ⟨second.1,first.trans second.2⟩

theorem ArgObject.different :
    Objects.Key.string ArgObject.callee ≠ Objects.Key.string ArgObject.caller := by
  decide +kernel

theorem ArgObject.locked_own (o : Object) :
    (ArgObject.locked o).own (.string ArgObject.caller) = some Accessor.restricted ∧
    (ArgObject.locked o).own (.string ArgObject.callee) = some Accessor.restricted ∧
    ∀ q, q ≠ .string ArgObject.caller → q ≠ .string ArgObject.callee →
      (ArgObject.locked o).own q = o.own q := by
  unfold ArgObject.locked ArgObject.putCallee ArgObject.putCaller
  refine ⟨?_,Object.own_put _ _ _,?_⟩
  · rw [Object.own_put_other _ (Ne.symm ArgObject.different),Object.own_put]
  · intro q a b
    rw [Object.own_put_other _ b,Object.own_put_other _ a]

def ArgObject.lock (f : T) (n : Nat) (s : T) :=
  T.node "spec_create_arguments_object_2" [f,yes,ArgObject.addr n,normalOut s emptyRV]

theorem ArgObject.lock_eq (ok : fn.val.ok = true) (state : StateOK st.val)
    (strict : bit.val = yes) (p : ptr.val = ArgObject.addr n)
    (ret : result.val = normalOut st.val emptyRV) :
    (F.spec_create_arguments_object_2_4 fn bit ptr result).val =
      ArgObject.lock fn.val n st.val := by
  change op {} "spec_create_arguments_object_2" [fn.val,bit.val,ptr.val,result.val] = _
  rw [strict,p,ret]
  exact node_eq r674 (Catch.four_ok ok yes_clean (pointer_clean _)
    (Outcome.clean (.terminated state (.normal .empty))))

theorem ArgObject.Layout.lock_reply (h : ArgObject.Layout st n o)
    (ok : fn.val.ok = true) (caller : o.own (.string ArgObject.caller) = none)
    (callee : o.own (.string ArgObject.callee) = none) :
    Response cfg post cx (ArgObject.lock fn.val n st.val)
      (normalOut h.final.val (ArgObject.addr n)) := by
  have write := h.write (cfg:=cfg) (cx:=cx) ArgObject.caller_ok h.protected caller
  have missing : (ArgObject.putCaller o).own (.string ArgObject.callee) = none :=
    (o.own_put_other ArgObject.different _).trans callee
  have finish := h.caller_set.callee_reply (cfg:=cfg) (cx:=cx) (post:=st) missing
  have defEq := ArgObject.request (n:=n) (ptr:=pointer n) rfl ArgObject.caller_word
    (ArgObject.denied_fields ArgObject.denied_eq)
  have next := ArgObject.continue_eq (n:=n) (ptr:=pointer n) rfl
    (ArgObject.positive h.caller_set.state) h.caller_set.state
  have last := h.final_state.1
  have done := Immutable.returned last.state last.live
  have void : (F.out_void_1 st).val = normalOut st.val emptyRV := Catch.void_eq h.state
  have start := ArgObject.lock_eq (n:=n) (ptr:=pointer n) ok h.state true_bit rfl void
  refine ⟨⟨_,_,start,done,.red_spec_create_arguments_object_2_strict
    ArgObject.throwing ArgObject.denied (F.out_ter_2 h.withCaller F.true_0) post cx fn (pointer n)
    st _ rfl rfl ((write.iff defEq).mpr (ArgObject.positive h.caller_set.state))
    ((finish.iff next).mpr done)⟩,?_⟩
  intro e out run code
  cases at_spec_create_arguments_object_2 run code (quiet_normal rfl h.state .empty) with
  | red_spec_create_arguments_object_2_non_strict =>
    have eq := (Catch.quad (unwrap r674 code).2).2.1
    rw [false_bit] at eq
    cases eq
  | red_spec_create_arguments_object_2_strict v a r _ _ _ p t _ hv ha first later =>
    obtain ⟨_,_,pEq,ret⟩ := Catch.quad (unwrap r674 code).2
    have eq : t = st := Subtype.ext (Catch.void_input ret)
    have val : v = ArgObject.throwing := hv
    have attrEq : a = ArgObject.denied := by rw [ha,val]; rfl
    rw [eq,attrEq] at first
    rw [eq,val,attrEq] at later
    have observed := write.force first
      (ArgObject.request pEq ArgObject.caller_word (ArgObject.denied_fields ArgObject.denied_eq))
    exact finish.force later (ArgObject.continue_eq pEq observed h.caller_set.state)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ArgObject.Layout.caller_set
#print axioms JsProof.JSCert.Source.ArgObject.Layout.final_state
#print axioms JsProof.JSCert.Source.ArgObject.different
#print axioms JsProof.JSCert.Source.ArgObject.locked_own
#print axioms JsProof.JSCert.Source.ArgObject.lock_eq
#print axioms JsProof.JSCert.Source.ArgObject.Layout.lock_reply
