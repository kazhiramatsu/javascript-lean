import Test262TemporalResolutionCall

/-!
Consume the entire source array in order, binding the unit of each
call lexically in its arrow. The constructor pair is allocated once
outside forEach. The theorem includes a concrete starting realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)

inductive Loop (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point) (i j : ObjectId)
    (since : Bool) (side : Side) : List Text → World S → World S → Prop where
  | done : Loop strict r fn a b i j since side [] w w
  | next : Comparison strict r fn a b i j since side name w t →
      Loop strict r fn a b i j since side tail t z →
      Loop strict r fn a b i j since side (name::tail) w z

def checks (a b : Point) (since : Bool) (side : Side) (xs : List Text) :=
  xs.all (fun x => (Resolution.run since side x a.payload b.payload).isSome)

theorem loop {S : Type} {r : Realm} {w : World S} {a b : Point} {since : Bool}
    {fn i j : ObjectId} {side : Side} {xs : List Text} (strict : Bool) (live : Live r (site a since) w)
    (clean : Pristine r fn w) (pair : Pair r w a b i j)
    (valid : b.payload.valid = true) (ok : checks a b since side xs = true) :
    ∃ z, Loop strict r fn a b i j since side xs w z ∧ w.extendsHeap z := by
  unfold checks at ok
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,current,wt⟩ := compare strict live clean pair valid ok.1
    obtain ⟨z,later,tz⟩ := ih (live.preserved wt) (clean.more wt) (pair.more wt) ok.2
    exact ⟨_,.next current later,World.append wt tz⟩

structure Program where
  actors : Actors
  side : Side
  units : List Text
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  let x := p.actors
  match x.points with
  | some (a,b) => x.site.target.admitted && !p.units.isEmpty &&
    checks (left x a b) (right x a b) x.since p.side p.units
  | none => false

def Runs (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  let x := p.actors
  ∃ a b i j u, Install x r w a b i j u ∧
    Loop strict r fn (left x a b) (right x a b) (left x i j) (right x i j)
      x.since p.side p.units u z

def Verified (strict : Bool) (p : Program) :=
  p.actors.site.target.Listed ∧ p.units.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) fn (w : World S),
      Live r p.actors.site w → Pristine r fn w →
      ∃ z, Runs strict p r fn w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check] at ok
  cases points : p.actors.points <;> rw [points] at ok
  · cases ok
  rename_i ab
  obtain ⟨a,b⟩ := ab
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,?_⟩
  intro S r fn w live clean
  have good := TemporalUnitOrder.both points
  obtain ⟨i,j,u,setup,wu⟩ := TemporalUnitOrder.install r w good
  obtain ⟨_,valid,eq⟩ := good.direction
  have here : Live r (site (left p.actors a b) p.actors.since) u :=
    eq.symm ▸ (live.preserved wu)
  obtain ⟨z,body,uz⟩ := loop strict here (clean.more wu) setup.2.2 valid ok.2
  exact ⟨_,⟨_,_,_,_,_,setup,body⟩,World.append wu uz⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r fn, ∃ w z : World Unit, Live r p.actors.site w ∧ Pristine r fn w ∧
      Runs strict p r fn w z ∧ w.extendsHeap z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness p.actors.site
  obtain ⟨z,run,ext⟩ := h.2.2 _ _ _ w live clean
  exact ⟨_,_,_,_,live,clean,run,ext⟩

end JsProof.Test262.TemporalResolution
