import Test262TemporalAlignedStep

/-!
The same object binds start across every iteration. For the pristine
array iterator, continue through the literal's elements in source order.
No disjoint-realm assumption is used between calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAligned
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {strict since : Bool} {p : Params} {xs : List Literal} {start : Source}

inductive Body (strict : Bool) (r : Realm) (fn : ObjectId) (since : Bool)
    (a : Point) (i : ObjectId) (m : Mode) : List Block → World S → World S → Prop where
  | done {w : World S} : Body strict r fn since a i m [] w w
  | more {w t z : World S} : Step strict r fn since a i m item w t →
      Body strict r fn since a i m tail t z → Body strict r fn since a i m (item::tail) w z

theorem body {items : List Block} (strict : Bool) (m : Mode) (first : Built start a)
    (held : Held r w a i) (live : Live r (site a since) w) (clean : Pristine r fn w)
    (ok : items.all (·.check since a) = true) :
    ∃ z, Body strict r fn since a i m items w z ∧ w.extendsHeap z := by
  induction items generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons h items ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,doIt,wt⟩ := execute strict m first held live clean ok.1
    obtain ⟨z,rest,tz⟩ := ih (held.more wt) (live.preserved wt) (clean.more wt) ok.2
    exact ⟨z,.more doIt rest,World.append wt tz⟩

inductive Loop (strict : Bool) (r : Realm) (fn : ObjectId) (since : Bool)
    (a : Point) (i : ObjectId) (items : List Block) : List Mode → World S → World S → Prop where
  | done {w : World S} : Loop strict r fn since a i items [] w w
  | more {w t z : World S} : Body strict r fn since a i m items w t →
      Loop strict r fn since a i items ms t z → Loop strict r fn since a i items (m::ms) w z

theorem loop {items : List Block} (strict : Bool) (modes : List Mode) (first : Built start a)
    (held : Held r w a i) (live : Live r (site a since) w) (clean : Pristine r fn w)
    (ok : items.all (·.check since a) = true) :
    ∃ z, Loop strict r fn since a i items modes w z ∧ w.extendsHeap z := by
  induction modes generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons m ms ih =>
    obtain ⟨t,doIt,wt⟩ := body strict m first held live clean ok
    obtain ⟨z,rest,tz⟩ := ih (held.more wt) (live.preserved wt) (clean.more wt)
    exact ⟨z,.more doIt rest,World.append wt tz⟩

structure Program where
  start : Source
  since : Bool
  modes : List Mode
  items : List Block
  deriving Lean.ToExpr, Repr

def Program.site (p : Program) : Site :=
  ⟨p.start.family,if p.since then .since else .until⟩

def check (p : Program) :=
  p.site.target.admitted && (p.start.point.any fun a => p.items.all (·.check p.since a))

def Run (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w z : World S) :=
  ∃ a i t, Built p.start a ∧ Created r w a i t ∧ Held r t a i ∧
    Loop strict r fn p.since a i p.items p.modes t z

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧
    ∀ (S : Type) (r : Realm) fn (w : World S), Live r p.site w → Pristine r fn w →
      ∃ z, Run strict r fn p w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨admitted,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,origin,checks⟩ := witness rest
  have first := built origin
  refine ⟨TemporalBuiltin.listed admitted,?_⟩
  intro S r fn w live clean
  have address : site a p.since = p.site := by
    rw [site,first.family]
    rfl
  rw [← address] at live
  obtain ⟨i,t,made,held,wt⟩ := TemporalRound.create r w first.valid
  obtain ⟨z,runs,tz⟩ := loop strict p.modes first held (live.preserved wt) (clean.more wt) checks
  exact ⟨z,⟨a,i,t,first,made,held,runs⟩,World.append wt tz⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r fn, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Run strict r fn p w z ∧ w.extendsHeap z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness p.site
  obtain ⟨z,actions,ext⟩ := h.2 _ _ _ _ live clean
  exact ⟨_,_,_,_,live,clean,actions,ext⟩

end JsProof.Test262.TemporalAligned
