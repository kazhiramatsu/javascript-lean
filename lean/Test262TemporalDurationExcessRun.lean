import Test262TemporalDurationExcessPairs

/-!
A successful check supplies a trace in every permitted context and an inhabited concrete starting world. The literal array contains both polarities of each of the four local bounds.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

structure Bounds where
  ms : Nat
  us : Nat
  ns : Nat
  deriving Lean.ToExpr

def Bounds.rows (b : Bounds) : List Term :=
  let first := [Term.mk .seconds (2^53-1),⟨.milli,b.ms⟩,⟨.micro,b.us⟩,⟨.nano,b.ns⟩]
  first ++ first.map (fun x => {x with coefficient := -x.coefficient})

inductive Program where
  | table (sub : Bool) (numbers : Bounds)
  | same (days : Term)
  | pair (stage : Stage) (left : Term) (sub : Bool) (right : Term)
  deriving Lean.ToExpr

def Program.subtract : Program → Bool
  | .same _ => false
  | .table flag _ | .pair _ _ flag _ => flag

def check : Program → Bool
  | .same x => repeatable false x
  | .pair stage x sub y => enough stage sub x y
  | .table sub numbers => numbers.rows.all (repeatable sub)

def Executed (strict : Bool) (e : Env) (w : World S) (p : Program) (t : World S) :=
  match p with
  | .same x => Single strict e w x t
  | .pair stage x sub y => Pair strict e w stage x sub y t
  | .table sub numbers =>
    IntrinsicOwn.Reads w.heap e.number (key "MAX_SAFE_INTEGER") (TemporalSubsecondShift.safeValue false) ∧
    Block strict e sub w numbers.rows t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {e : Env} {w : World S}, Context e p.subtract w →
    ∃ t, Executed strict e w p t ∧ w.extendsHeap t

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S e w h
  cases p with
  | same _ => exact single strict h ok
  | pair _ _ _ _ => exact pair strict h ok
  | table sub numbers =>
    obtain ⟨t,start,ext⟩ := block strict (xs := numbers.rows) h (show 8 ≤ Arrays.maxLength by decide) ok
    exact ⟨_,⟨h.max.read,start⟩,ext⟩

theorem realized {p} (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t := by
  have ctx := Example.context p.subtract
  obtain ⟨t,run,_⟩ := verified ok strict ctx
  exact ⟨_,_,_,ctx,run⟩

end JsProof.Test262.TemporalDurationExcess
