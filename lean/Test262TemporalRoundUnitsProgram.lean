import Test262TemporalRoundUnitsLoop

/-!
Each pass takes a fresh length snapshot over the same unit array.
No empty input or unused list of callbacks establishes conformance.
Every admissible realm has a complete run and we separately exhibit one.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)

structure Program where
  receiver : String
  input : Input
  units : List Text
  passes : List Style
  deriving Lean.ToExpr

def Program.site (p : Program) : Site := ⟨p.input.family,.round⟩

def check (q : Program) : Bool :=
  q.site.target.admitted && decide (0 < q.units.length ∧ q.units.length ≤ Arrays.maxLength) &&
    !q.passes.isEmpty && (TemporalRound.prepare q.input).any (fun p => checks p q.units)

inductive Visits (strict : Bool) (r : Realm) (fn : ObjectId) (p : Point) (i a : ObjectId)
    (xs : List Text) : List Style → World S → World S → Prop where
  | done : Visits strict r fn p i a xs [] w w
  | more {s ss} :
      IntrinsicOwn.Reads w.heap a Assign.lengthKey (.primitive (.number (.ofNat xs.length))) →
      Loop strict r fn p i s a xs.length 0 xs w t →
      Visits strict r fn p i a xs ss t z →
      Visits strict r fn p i a xs (s::ss) w z

variable {S : Type} {r : Realm} {p : Point} {i j k fn : ObjectId} {x : Text}
  {w t z : World S} {y : Payload} {strict : Bool} {u : Measure}
variable {xs : List Text} {q : Program}

theorem visits (strict : Bool) (ss : List Style) (ctx : Context r fn p i w)
    (data : TemporalTypes.Available w j xs.length 0 (xs.map unit)) (ok : checks p xs = true) :
    ∃ z, Visits strict r fn p i j xs ss w z ∧ w.extendsHeap z := by
  induction ss generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons s ss ih =>
    obtain ⟨len,_⟩ := data.2 _ (World.unchanged _)
    obtain ⟨t,first,wt⟩ := loop strict s ctx data ok
    obtain ⟨z,rest,tz⟩ := ih (ctx.keep wt) (data.later wt)
    exact ⟨_,.more len first rest,World.append wt tz⟩

def Executed (strict : Bool) (q : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  ∃ p i u a t, TemporalRound.Converted q.input p ∧ Created r w p i u ∧
    Bound strict q.receiver (.object i) ∧ TemporalTypes.Literal r u (q.units.map unit) a t ∧
    Visits strict r fn p i a q.units q.passes t z ∧ Held r z p i ∧ w.extendsHeap z

def Verified (strict : Bool) (q : Program) :=
  q.site.target.Listed ∧ 0 < q.units.length ∧ q.passes.isEmpty = false ∧
    ∀ {S} (r : Realm) (fn : ObjectId) (w : World S), Live r q.site w → Pristine r fn w →
      ∃ z, Executed strict q r fn w z

theorem verified (ok : check q = true) (strict : Bool) : Verified strict q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨listed,nonempty,boundary⟩,passes⟩,tested⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,nonempty,passes,?_⟩
  intro S r fn w live clean
  cases eq : TemporalRound.prepare q.input with
  | none => rw [eq] at tested; cases tested
  | some p =>
    rw [eq] at tested
    have converted := TemporalRound.converted eq
    obtain ⟨i,u,made,held,wu⟩ := TemporalRound.create r w (p := p) converted.valid
    have small : (q.units.map unit).length ≤ Arrays.maxLength := by rw [List.length_map]; exact boundary
    obtain ⟨a,t,lit,data,ut⟩ := TemporalTypes.literal r u small
    rw [List.length_map] at data
    have same : p.site = q.site := by rw [TemporalRound.Point.site,Program.site,converted.family]
    have wt := World.append wu ut
    have ctx : Context r fn p i t :=
      ⟨by rw [same]; exact live.preserved wt,clean.more wt,held.more ut⟩
    obtain ⟨z,run,tz⟩ := visits strict q.passes ctx data tested
    exact ⟨z,p,i,u,a,t,converted,made,bound _ _ _,lit,run,ctx.input.more tz,World.append wt tz⟩

theorem realized (ok : Verified strict q) :
    ∃ r fn, ∃ w z : World Unit, Live r q.site w ∧ Pristine r fn w ∧ Executed strict q r fn w z := by
  obtain ⟨r,fn,w,live,pristine⟩ := TemporalPrecision.witness q.site
  obtain ⟨z,run⟩ := ok.2.2.2 r fn w live pristine
  exact ⟨_,_,_,_,live,pristine,run⟩

end JsProof.Test262.TemporalRoundUnits
