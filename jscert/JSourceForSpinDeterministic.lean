import JSourceForSpinExamples

/-! A clause has a unique successor when evaluated by a witness of a complete turn. -/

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

open Typed.Invariant.Script
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}
open ForLoop (some_clean some_value optional_inj receipt_clean invert false_receipt reply_ok)
open Local (Evaluation)
variable {next : E .t_state} {atomExpr observed : T}
variable {entry middle : E .t_state}
variable {count length : Nat} {saved : Switch.Saved}
  {inv : E .t_state → Switch.Saved → Prop}
variable {states : Nat → E .t_state} {values : Nat → Switch.Saved}
variable {other : E .t_state} {more : Switch.Saved}
  {guards updates : E (.opt .t_expr)}

theorem Spin.Check.unique (a : Spin.Check cfg cx st guard post)
    (b : Spin.Check cfg cx st guard other) : post = other := by
  generalize eq : guard = conditions at b
  cases a with
  | omitted =>
    cases b with
    | omitted => rfl
    | holds h => exact False.elim (none_ne_some
        ((congrArg Subtype.val eq).trans (some_value h.source.clean)))
  | @holds e _ first =>
    cases b with
    | omitted => exact False.elim (some_ne_none ((congrArg Subtype.val eq).trans no_init))
    | holds second =>
      cases optional_inj second.source.clean eq
      have check := first.invoke (st:=st) (cx:=cx) (p:=e) rfl rfl rfl
      exact Subtype.ext (Branch.read_receipt ((second.characterize rfl rfl rfl).mp check)).1

theorem Spin.Update.unique (a : Spin.Update cfg cx st change post)
    (b : Spin.Update cfg cx st change other) : post = other := by
  generalize eq : change = updates at b
  cases a with
  | omitted =>
    cases b with
    | omitted => rfl
    | executed h => exact False.elim (none_ne_some
        ((congrArg Subtype.val eq).trans (some_value h.source.clean)))
  | executed first =>
    cases b with
    | omitted => exact False.elim (some_ne_none ((congrArg Subtype.val eq).trans no_init))
    | executed second =>
      have same := optional_inj (e:=second.expr) second.source.clean eq
      exact Subtype.ext (read_answer (second.force first.run (congrArg Subtype.val same))).1

theorem Spin.Turn.unique (a : Spin.Turn cfg cx labs guard change p st m post slot)
    (b : Spin.Turn cfg cx labs guard change p st m other more) : post = other ∧ slot = more := by
  obtain ⟨_,_,_,_,e₁,m₁,o₁,r₁,c₁,b₁,h₁,s₁,_,u₁⟩ := a
  obtain ⟨_,_,_,_,e₂,m₂,o₂,r₂,c₂,b₂,h₂,s₂,_,u₂⟩ := b
  cases c₁.unique c₂
  cases b₁.unique b₂.run
  obtain ⟨eq,result⟩ := h₁.read h₂.identify
  have same : r₂ = r₁ := congrArg Subtype.val result
  cases eq
  cases same
  exact ⟨u₁.unique u₂,Subtype.ext (s₁.trans s₂.symm)⟩

theorem Spin.Prefix.unique (a : Spin.Prefix cfg cx labs guard change p n st m post slot)
    (b : Spin.Prefix cfg cx labs guard change p n st m other more) :
    post = other ∧ slot = more := by
  induction a with
  | nil =>
    cases b
    exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases b with
    | cons first tail =>
      obtain ⟨rfl,rfl⟩ := step.unique first
      exact ih tail

theorem Spin.Trace.at_turn {otherStates : Nat → E .t_state} {otherValues : Nat → Switch.Saved}
    (a : Spin.Trace cfg cx labs guard change p states values)
    (b : Spin.Trace cfg cx labs guard change p otherStates otherValues)
    (start : states 0 = otherStates 0) (saved : values 0 = otherValues 0) (n : Nat) :
    states n = otherStates n ∧ values n = otherValues n := by
  have path := b.take n
  rw [← start,← saved] at path
  exact (a.take n).unique path

theorem Spin.Trace.unique {otherStates : Nat → E .t_state} {otherValues : Nat → Switch.Saved}
    (a : Spin.Trace cfg cx labs guard change p states values)
    (b : Spin.Trace cfg cx labs guard change p otherStates otherValues)
    (start : states 0 = otherStates 0) (saved : values 0 = otherValues 0) :
    states = otherStates ∧ values = otherValues :=
  ⟨funext fun k => (a.at_turn b start saved k).1,funext fun k => (a.at_turn b start saved k).2⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Check.unique
#print axioms JsProof.JSCert.Source.Spin.Update.unique
#print axioms JsProof.JSCert.Source.Spin.Turn.unique
#print axioms JsProof.JSCert.Source.Spin.Prefix.unique
#print axioms JsProof.JSCert.Source.Spin.Trace.at_turn
#print axioms JsProof.JSCert.Source.Spin.Trace.unique
