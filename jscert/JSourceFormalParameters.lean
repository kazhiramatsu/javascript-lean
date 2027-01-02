import JSourceFormalArguments

/-! The one-parameter judgment computes a unique normal store for every list in the shared domain. -/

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

variable {vs : List Flow.Val} {s t : T}

def Formal.request (vs : List Flow.Val) (l k : T) (strict : Bool) :=
  T.node "spec_binding_inst_formal_params" [Formal.argv vs,l,ls [k],Concrete.flag strict]

def Formal.Binds (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx) (vs : List Flow.Val)
    (l k : T) (strict : Bool) (post : E .t_state) :=
  Response cfg st cx (Formal.request vs l k strict) (normalOut post.val emptyRV)

theorem Formal.Setup.bind
    (h : Formal.Setup cfg st cx l k (.val (GuardInput.actual vs)) strict bit mid post)
    (input : Formal.Values st.val vs) : Formal.Binds cfg st cx vs l k strict post := by
  obtain ⟨arg,rest,provided,head⟩ := input.supplies
  refine ⟨⟨_,_,?_,Catch.void_eq h.set.final,h.run provided head⟩,
    fun run code => h.force (Formal.actual vs) run code⟩
  have names : (F.sym47 h.place.key F.nil_0).val = ls [k] := by
    change op {} "::" [k,(@F.nil_0 .t_string).val] = _
    rw [nil_eq]
    exact compute_eq r47 (both_ok h.place.name.clean Catch.nil_ok) rfl
  change op {} _ [Formal.argv vs,l,(F.sym47 h.place.key F.nil_0).val,Concrete.flag strict] = _
  rw [names]
  have clean : Typed.Invariant.Source (.seq .t_string) (ls [k]) := .cons (.text h.place.name) .nil
  exact node_eq r524 (Catch.four_ok input.list.2 h.place.live_key clean.clean (Branch.boolean_clean _))

theorem Formal.fresh (cfg : Input) (cx : E .t_execution_ctx) (h : Record st.val l d)
    (named : Name k) (miss : getKey d k = absent) (strict : Bool) (input : Formal.Values st.val vs) :
    Formal.Binds cfg st cx vs l k strict (h.installed named false input.input) := by
  have value := input.input
  have next : Cell (h.next named false).val l (seeded d k false) k false Concrete.undef :=
    h.newCell named false
  have saved : Cell (h.installed named false value).val l
      (table d k false (.val (GuardInput.actual vs))) k false (.val (GuardInput.actual vs)) :=
    h.install named false value
  have setup : Formal.Setup cfg st cx l k (.val (GuardInput.actual vs)) strict false
      (h.next named false) (h.installed named false value) :=
    ⟨⟨h.state,h.live,named⟩,value,h.skipped named miss,(fun bad => nomatch bad),
      fun _ => Formal.create h named miss,
      next.place,value.later (h.edited _ _ _).later,saved.state,h.rewrite named false strict value⟩
  exact setup.bind input

theorem Formal.existing (cfg : Input) (cx : E .t_execution_ctx) {free : Bool}
    (cell : Cell st.val l d k free y) (strict : Bool) (input : Formal.Values st.val vs) :
    Formal.Binds cfg st cx vs l k strict (cell.after input.input) := by
  have value := input.input
  have saved := cell.install cell.name free value
  have setup : Formal.Setup cfg st cx l k (.val (GuardInput.actual vs)) strict true
      st (cell.after value) :=
    ⟨cell.place,value,cell.asked,fun _ => rfl,(fun bad => nomatch bad),
      cell.place,value,saved.state,cell.assign strict value⟩
  exact setup.bind input

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.Setup.bind
#print axioms JsProof.JSCert.Source.Formal.fresh
#print axioms JsProof.JSCert.Source.Formal.existing
