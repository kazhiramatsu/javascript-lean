import Test262TemporalCoercionCall

/-!
Thread one world through the seven callback invocations. Throws leave
fresh error objects behind and the duration assertions inspect the two
normal completions in their respective lexical callbacks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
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
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}

inductive Series (strict : Bool) (r : Realm) (err : TypeErrorInfo) (fn : ObjectId)
    (a b : Point) (i j : ObjectId) (since : Bool) (answers : Answers) :
    List InputCase → World S → World S → Prop where
  | done {w : World S} : Series strict r err fn a b i j since answers [] w w
  | step {w t z : World S} : Call strict r err fn a b i j since answers c w t →
      Series strict r err fn a b i j since answers xs t z →
      Series strict r err fn a b i j since answers (c::xs) w z

theorem series {answers} (strict : Bool) (h : Context r err (site a since) fn w)
    (pair : Pair r w a b i j) (valid : b.payload.valid = true)
    (order : ∃ g, Options.readOrder .difference a.payload.family = some (Options.diff g))
    (ok : replies since a b answers = true) (xs : List InputCase) :
    ∃ z, Series strict r err fn a b i j since answers xs w z ∧ w.extendsHeap z := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons c cs ih =>
    obtain ⟨t,head,wt⟩ := call strict h pair valid order ok c
    obtain ⟨z,tail,tz⟩ := ih (h.more wt) (pair.more wt)
    exact ⟨_,.step head tail,World.append wt tz⟩

structure Program where
  actors : Actors
  answers : Answers
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  let x := p.actors
  match x.points with
  | some (a,b) => x.site.target.admitted && (UnitOrder.group x.earlier.family).isSome &&
    replies x.since (left x a b) (right x a b) p.answers
  | none => false

def Runs (strict : Bool) (p : Program) (r : Realm) (err : TypeErrorInfo) (fn : ObjectId)
    (w z : World S) :=
  let x := p.actors
  ∃ a b i j u, Install x r w a b i j u ∧
    Series strict r err fn (left x a b) (right x a b) (left x i j) (right x i j)
      x.since p.answers casesInOrder u z

def Verified (strict : Bool) (p : Program) :=
  p.actors.site.target.Listed ∧
    ∀ (S : Type) (r : Realm) err fn (w : World S),
      Context r err p.actors.site fn w → ∃ z, Runs strict p r err fn w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check] at ok
  cases points : p.actors.points <;> rw [points] at ok
  · cases ok
  rename_i ab
  obtain ⟨a,b⟩ := ab
  simp only [Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1,?_⟩
  intro S r err fn w ctx
  have good := TemporalUnitOrder.both points
  obtain ⟨i,j,u,setup,wu⟩ := TemporalUnitOrder.install r w good
  obtain ⟨family,valid,eq⟩ := good.direction
  have existsGroup : ∃ g, UnitOrder.group p.actors.earlier.family = some g := by
    have valid := ok.1.2
    cases gh : UnitOrder.group p.actors.earlier.family with
    | none => rw [gh] at valid; cases valid
    | some g => exact ⟨g,rfl⟩
  obtain ⟨g,hg⟩ := existsGroup
  have here : Context r err (site (left p.actors a b) p.actors.since) fn u :=
    eq.symm ▸ (ctx.more wu)
  have order := UnitOrder.order (family.symm ▸ hg : UnitOrder.group
    (left p.actors a b).payload.family = some g)
  obtain ⟨z,body,uz⟩ := series strict here setup.2.2 valid ⟨g,order⟩ ok.2 casesInOrder
  exact ⟨_,⟨_,_,_,_,_,setup,body⟩,World.append wu uz⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r err fn, ∃ w z : World Unit, Context r err p.actors.site fn w ∧
      Runs strict p r err fn w z ∧ w.extendsHeap z := by
  have initial := witness p.actors.site
  obtain ⟨z,body,ext⟩ := h.2 _ _ _ _ _ initial
  exact ⟨_,_,_,_,_,initial,body,ext⟩

end JsProof.Test262.TemporalCoercion
