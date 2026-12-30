import Test262TemporalStepRoundCall

/-!
Execute the nonempty list in one realm. Every result object and
options object remains allocated when evaluating the next call, and
the receiver stays branded with the original payload.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStepRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live Enters MemberLookup)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag Seen Entries)
open TemporalStringPrecision (Bound bound)
open Objects.Temporal.Options (Field Measure)
open TemporalLex (Reader take word string)
open Resolution (guard_true)
open TemporalHelpers (Helper)
open TemporalIncrement (Expr)
open TemporalRoundUnits (Added)
open Assign (bind_some_iff)
open TemporalRoundUnits (Context)

structure Program where
  name : String
  input : Input
  rows : List Row
  deriving Lean.ToExpr

def Program.site (b : Program) : Site := ⟨b.input.family,.round⟩

def check (helpers : Bool) (b : Program) : Bool :=
  b.site.target.admitted && !b.rows.isEmpty &&
    (TemporalRound.prepare b.input).any (fun p => b.rows.all (test helpers p))

inductive Run (helpers strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i : ObjectId) :
    World S → List Row → World S → Prop where
  | done : Run helpers strict r fn p i w [] w
  | more : Call helpers strict r fn p i x w t → w.extendsHeap t →
      Run helpers strict r fn p i t xs z → Run helpers strict r fn p i w (x::xs) z

variable {S : Type} {r : Realm} {fn i : ObjectId} {w t : World S}
  {p : Point} {b : Program} {xs : List Row} {strict helpers : Bool}

theorem run (strict : Bool) (ctx : Context r fn p i w) (ok : xs.all (test helpers p) = true) :
    ∃ t, Run helpers strict r fn p i w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,first,wu⟩ := invoke strict ctx ok.1
    obtain ⟨v,rest,uv⟩ := ih (ctx.keep wu) ok.2
    exact ⟨_,.more first wu rest,World.append wu uv⟩

def Executed (helpers strict : Bool) (r : Realm) (fn : ObjectId)
    (b : Program) (w z : World S) :=
  ∃ p i t, TemporalRound.Converted b.input p ∧ Created r w p i t ∧
    Bound strict b.name (.object i) ∧ Run helpers strict r fn p i t b.rows z ∧
    Held r z p i ∧ w.extendsHeap z

def Verified (helpers strict : Bool) (b : Program) :=
  b.site.target.Listed ∧ b.rows.isEmpty = false ∧
    ∀ {S} (r : Realm) (fn : ObjectId) (w : World S), Live r b.site w → Pristine r fn w →
      ∃ t, Executed helpers strict r fn b w t

theorem verified (ok : check helpers b = true) (strict : Bool) : Verified helpers strict b := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨listed,nonempty⟩,tested⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,nonempty,?_⟩
  intro S r fn w live clean
  cases eq : TemporalRound.prepare b.input with
  | none => rw [eq] at tested; cases tested
  | some p =>
    rw [eq] at tested
    have cv := TemporalRound.converted eq
    obtain ⟨i,u,made,held,wu⟩ := TemporalRound.create r w cv.valid
    have same : p.site = b.site := by rw [TemporalRound.Point.site,Program.site,cv.family]
    have ctx : Context r fn p i u :=
      ⟨by rw [same]; exact live.preserved wu,clean.more wu,held⟩
    obtain ⟨z,body,uz⟩ := run strict ctx (helpers := helpers) (xs := b.rows) tested
    exact ⟨z,p,i,u,cv,made,bound _ _ _,body,held.more uz,World.append wu uz⟩

theorem realized (ok : Verified helpers strict b) :
    ∃ r fn, ∃ w z : World Unit, Live r b.site w ∧ Pristine r fn w ∧
      Executed helpers strict r fn b w z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness b.site
  obtain ⟨z,body⟩ := ok.2.2 r fn w live clean
  exact ⟨_,_,_,_,live,clean,body⟩

end JsProof.Test262.TemporalStepRound
