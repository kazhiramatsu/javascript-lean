import JSourceForFlowBody

/-! Pair one body derivation with a nonempty VM trace at each visit to the loop head. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels emptyLabel)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}

variable {A : Type}

def ParsedFor.Step (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx) (jump : Bool)
    (m : Flow.Module) (s : Flow.World) (a b : VM.Stack Flow.World Request Reply A Reply) : Prop :=
  Spin.Turn cfg cx labels ParsedFor.guard F.None_0 (ParsedFor.block jump)
    st F.resvalue_empty_0 st F.resvalue_empty_0 ∧
  ∃ next, VM.step (expand m) (ParsedFor.head jump s a) = .more next ∧
    VM.Trace (expand m) next (ParsedFor.head jump s b)

theorem ParsedFor.align (cfg : Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (jump : Bool) (m : Flow.Module)
    (s : Flow.World) (stack : VM.Stack Flow.World Request Reply A Reply) (k : Nat) :
    ParsedFor.Step cfg st cx jump m s
      (ParsedFor.frames stack k) (ParsedFor.frames stack (k+1)) :=
  ⟨ParsedFor.iteration cfg state context jump,ParsedFor.cycle m jump s _⟩

theorem ParsedFor.correspond (cfg : Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) (jump : Bool) (m : Flow.Module)
    (s : Flow.World) (stack : VM.Stack Flow.World Request Reply A Reply) (k : Nat) :
    Spin.Prefix cfg cx labels ParsedFor.guard F.None_0 (ParsedFor.block jump)
      k st F.resvalue_empty_0 st F.resvalue_empty_0 ∧
    VM.Trace (expand m) (ParsedFor.head jump s stack)
      (ParsedFor.head jump s (ParsedFor.frames stack k)) := by
  induction k with
  | zero => exact ⟨.nil,.refl⟩
  | succ k ih =>
    obtain ⟨turn,_,first,more⟩ := ParsedFor.align cfg state context jump m s stack k
    exact ⟨ih.1.append (.cons turn .nil),ih.2.trans (.next first more)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ParsedFor.align
#print axioms JsProof.JSCert.Source.ParsedFor.correspond
