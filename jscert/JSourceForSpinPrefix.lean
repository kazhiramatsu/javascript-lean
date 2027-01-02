import JSourceForSpinTurn

/-! A path can be replayed before a finite exit and bounds the depth of any such proof. -/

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

inductive Spin.Prefix (cfg : Input) (cx : E .t_execution_ctx) (labs : Switch.Labels)
    (guard change : E (.opt .t_expr)) (p : E .t_stat) :
    Nat → E .t_state → Switch.Saved → E .t_state → Switch.Saved → Prop where
  | nil {s m} : Prefix cfg cx labs guard change p 0 s m s m
  | cons {n s m t v u w} (step : Spin.Turn cfg cx labs guard change p s m t v)
      (more : Prefix cfg cx labs guard change p n t v u w) :
      Prefix cfg cx labs guard change p (n+1) s m u w

theorem Spin.Prefix.append (start : Spin.Prefix cfg cx labs guard change p count st m next saved)
    (tail : Spin.Prefix cfg cx labs guard change p length next saved post slot) :
    Spin.Prefix cfg cx labs guard change p (count+length) st m post slot := by
  induction start with
  | nil => simpa using tail
  | cons step _ ih =>
    rw [Nat.succ_add]
    exact .cons step (ih tail)

theorem Spin.Prefix.prepend (path : Spin.Prefix cfg cx labs guard change p count st m post slot)
    (tail : Exact cfg post cx (F.stat_for_2_5 labs slot guard change p) out) :
    Exact cfg st cx (F.stat_for_2_5 labs m guard change p) out := by
  induction path with
  | nil => exact tail
  | cons step _ ih => exact step.prepend (ih tail)

theorem Spin.Prefix.peel (path : Spin.Prefix cfg cx labs guard change p count st m post slot)
    (run : Control.Bounded cfg (n + 6 * count)
      (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    Control.Bounded cfg n (.stat post cx (F.stat_for_2_5 labs slot guard change p) out) := by
  induction path with
  | nil => exact run
  | cons step _ ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at run
    exact ih (step.peel run)

theorem Spin.Prefix.height (path : Spin.Prefix cfg cx labs guard change p count st m post slot)
    (run : Control.Bounded cfg n (.stat st cx (F.stat_for_2_5 labs m guard change p) out)) :
    6 * count < n := by
  apply Nat.lt_of_not_ge
  intro tooSmall
  have zero := path.peel (n:=0) (run.le (by rw [Nat.zero_add]; exact tooSmall))
  cases zero

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.Prefix.append
#print axioms JsProof.JSCert.Source.Spin.Prefix.prepend
#print axioms JsProof.JSCert.Source.Spin.Prefix.peel
#print axioms JsProof.JSCert.Source.Spin.Prefix.height
