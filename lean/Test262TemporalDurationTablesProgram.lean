import Test262TemporalDurationTablesLoop

/-!
Execution starts from any heap satisfying the installation
conditions. Both arrays use the same receiver. Its internal payload
and own properties survive both loops.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

structure Program where
  input : Input
  subtract : Bool
  hi : Table
  lo : Table
  deriving Lean.ToExpr

def Program.site (p : Program) := TemporalDurationTables.site p.input.family p.subtract

def check (helper : Bool) (p : Program) : Bool :=
  p.site.target.admitted && p.input.evaluate.any (fun x =>
    table helper x p.subtract p.hi && table helper x p.subtract p.lo)

def Initial (r : Realm) (fn : ObjectId) (p : Program) (w : World S) :=
  Ambient r p.site w ∧ Pristine r fn w

def Executed (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w t : World S) :=
  ∃ x i u z, New r w p.input i u ∧ Bound strict "instance" (.object i) ∧
    Stored r u i x ∧ Ran strict r fn i x p.subtract "maxCases" p.hi u z ∧
    Ran strict r fn i x p.subtract "minCases" p.lo z t ∧ Stored r t i x ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ ∀ {S} (r : Realm) (fn : ObjectId) (w : World S), Initial r fn p w →
    ∃ t, Executed strict r fn p w t

variable {helper strict : Bool} {p : Program}

theorem verified (ok : check helper p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨siteOk,tables⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨TemporalBuiltin.listed siteOk,?_⟩
  intro S r fn w initial
  cases hit : p.input.evaluate with
  | none => rw [hit] at tables; cases tables
  | some x =>
    rw [hit] at tables
    change (table helper x p.subtract p.hi && table helper x p.subtract p.lo) = true at tables
    obtain ⟨hi,lo⟩ := Bool.and_eq_true_iff.mp tables
    have valid := TemporalConstruct.valid hit
    obtain ⟨i,u,made,stored,wu⟩ := TemporalDurationString.allocate r w valid.2.2.2
    have ctx : Context r fn i x p.subtract u :=
      ⟨by rw [valid.2.2.1]; exact initial.1.keep wu,initial.2.preserved wu,stored⟩
    obtain ⟨z,high,uz⟩ := ran strict "maxCases" ctx hi
    obtain ⟨t,low,zt⟩ := ran strict "minCases" (ctx.keep uz) lo
    have ut := World.append uz zt
    exact ⟨_,x,i,u,z,⟨_,hit,valid,made.result,made.created⟩,bound _ _ _,stored,high,low,
      stored.keep ut,World.append wu ut⟩

theorem realized (h : Verified strict p) :
    ∃ r fn, ∃ w t : World Unit, Initial r fn p w ∧ Executed strict r fn p w t := by
  obtain ⟨r,fn,w,amb,clean⟩ := possible p.site
  have init : Initial r fn p w := ⟨amb,clean⟩
  obtain ⟨t,run⟩ := h.2 r fn w init
  exact ⟨r,fn,w,t,init,run⟩

end JsProof.Test262.TemporalDurationTables
