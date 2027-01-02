import JSourceFormalProgram

/-! Both stages of immutable lexical bindings preserve typed records and the allocation frontier. -/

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

def Immutable.waiting := atom "mutability_uninitialized_immutable"
def Immutable.fixed := atom "mutability_immutable"

theorem Immutable.before : F.mutability_uninitialized_immutable_0.val = Immutable.waiting :=
  node_eq (xs:=[]) r314 rfl

theorem Immutable.after : F.mutability_immutable_0.val = Immutable.fixed :=
  node_eq (xs:=[]) r311 rfl

theorem Immutable.waiting_ok : Mutable Immutable.waiting := .inr (.inr (.inr rfl))
theorem Immutable.fixed_ok : Mutable Immutable.fixed := .inr (.inr (.inl rfl))

theorem Immutable.waiting_typed : Has .t_mutability Immutable.waiting :=
  Immutable.before ▸ F.mutability_uninitialized_immutable_0.property

theorem Immutable.fixed_typed : Has .t_mutability Immutable.fixed :=
  Immutable.after ▸ F.mutability_immutable_0.property

def Immutable.created (h : Record st.val l d) (key : Name k) : E .t_state :=
  ⟨_,h.write_typed st.property key Immutable.waiting_typed Immutable.waiting_ok (.primitive .undef)⟩

def Immutable.frozen (h : Record st.val l d) (key : Name k) (live : Typed.Invariant.Value st.val x) :
    E .t_state := ⟨_,h.write_typed st.property key Immutable.fixed_typed Immutable.fixed_ok live⟩

def Immutable.staged (d k : T) := putKey d k (pair Immutable.waiting Concrete.undef)

def Immutable.ready (d k x : T) := putKey d k (pair Immutable.fixed x)

theorem Immutable.initial (h : Record st.val l d) (key : Name k) :
    Record (Immutable.created h key).val l (Immutable.staged d k) :=
  h.write key Immutable.waiting_ok (.primitive .undef)

theorem Immutable.final (h : Record st.val l d) (key : Name k)
    (live : Typed.Invariant.Value st.val x) :
    Record (Immutable.frozen h key live).val l (Immutable.ready d k x) :=
  h.write key Immutable.fixed_ok live

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.before
#print axioms JsProof.JSCert.Source.Immutable.after
#print axioms JsProof.JSCert.Source.Immutable.waiting_ok
#print axioms JsProof.JSCert.Source.Immutable.fixed_ok
#print axioms JsProof.JSCert.Source.Immutable.waiting_typed
#print axioms JsProof.JSCert.Source.Immutable.fixed_typed
#print axioms JsProof.JSCert.Source.Immutable.initial
#print axioms JsProof.JSCert.Source.Immutable.final
