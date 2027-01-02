import JSourcePreventTrace

/-! Match both post-state queries at every Boolean result. This checks
    the changed object and the unmodified object in the same heap. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}
variable {g : Option Nat} {en co : Bool} {lhs rhs : E .t_expr}
  {entry middle : E .t_state} {k : Nat}

def Prevent.Matches (cfg : Input) (cx : E .t_execution_ctx) (s : E .t_state)
    (h : Prevent.World) : Prop :=
  ∀ (p : Nat), p = 1 ∨ p = 2 → ∀ b : Bool,
    Integrity.ordinary.extensible h p = some (.normal b,h) ↔
      Execution.Derives cfg (.expr s cx (Prevent.observe (addressOf (65536 + p)))
        (F.out_ter_2 s (StringDefine.throwing b)))

theorem Prevent.same_flag {u v : Bool} (ok : StateOK st.val) :
    F.out_ter_2 st (StringDefine.throwing u) = F.out_ter_2 st (StringDefine.throwing v) ↔
      u = v := by
  constructor
  · intro eq
    have raw := congrArg Subtype.val eq
    rw [bit_out ok (StringDefine.mode_eq u),bit_out ok (StringDefine.mode_eq v)] at raw
    exact (Bits.flag_eq _ _).mp (by
      have h := (pair_args (T.node.inj raw).2).2
      exact (triple (T.node.inj h).2).2.1)
  · rintro rfl
    rfl

theorem Prevent.matches {a b : Bool} {log : Accessor.Log}
    (ok : StateOK st.val)
    (parent : ∀ out, Execution.Derives cfg (.expr st cx (Prevent.observe (addressOf 65537)) out)
      ↔ out = F.out_ter_2 st (StringDefine.throwing a))
    (child : ∀ out, Execution.Derives cfg (.expr st cx (Prevent.observe (addressOf 65538)) out)
      ↔ out = F.out_ter_2 st (StringDefine.throwing b)) :
    Prevent.Matches cfg cx st (Prevent.graph word a b log) := by
  intro p hp bit
  rcases hp with rfl | rfl
  · rw [(Prevent.flags word a b log).1,show 65536 + 1 = 65537 from rfl,parent,
      Prevent.same_flag ok]
    simp [eq_comm]
  · rw [(Prevent.flags word a b log).2,show 65536 + 2 = 65538 from rfl,child,
      Prevent.same_flag ok]
    simp [eq_comm]

theorem Prevent.child_matches (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx)
    (log : Accessor.Log) :
    Prevent.Matches cfg cx (Prevent.finish valid) (Prevent.graph word true false log) := by
  have old := Prevent.frame (Prevent.row valid) (Accessor.final valid Prevent.live).state
    (Prevent.parent valid) (by simp [addressOf,loc])
  have field : slot (getObj (Prevent.finish valid).val (loc 57)) "object_call_" =
      present (.node "call_prealloc" [loc 57]) := by
    rw [Prevent.end_slot valid (by decide)]
    exact Prevent.test_call
  exact Prevent.matches (Prevent.end_state valid).1
    (fun _ => Prevent.observe_iff old field) (fun _ => Prevent.after_test valid)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.same_flag
#print axioms JsProof.JSCert.Source.Prevent.matches
#print axioms JsProof.JSCert.Source.Prevent.child_matches
