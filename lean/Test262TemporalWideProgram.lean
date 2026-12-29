import Test262TemporalWideFollow

/-!
Keep the receiver and other in lexical order for both signs. The
actual returned object supplies the getter, formatting and addition,
and is also the second operand of compare.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWide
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
open Objects.Temporal.Wide (Expected)
open IntrinsicOwn (HasSlot)

structure Program where
  receiver : Source
  other : Source
  since : Bool
  expected : Expected
  deriving Repr, Lean.ToExpr

/-- Source order is also argument order, including negative since calls. -/
def Program.actors (p : Program) : Actors := ⟨p.receiver,p.other,false⟩
def Program.address (p : Program) : Site :=
  ⟨p.receiver.family,if p.since then .since else .until⟩

def check (p : Program) :=
  match p.actors.points with
  | some (a,b) => p.address.target.admitted && decide (p.address.family ≠ Family.duration) &&
    Wide.verify p.since a.payload b.payload p.expected
  | none => false

def Runs (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w z : World S) :=
  ∃ a b i j u d k v, Install p.actors r w a b i j u ∧
    Wide.Result p.since a.payload b.payload p.expected d ∧
    TemporalResolution.Call strict r fn a b i j p.since .largest
      (Resolution.plural .microsecond) u d k v ∧
    Follow strict r v k d p.expected z

def Verified (strict : Bool) (p : Program) :=
  p.address.target.Listed ∧ p.address.family ≠ Family.duration ∧
  ∀ (S : Type) (r : Realm) fn (w : World S), Global r p.address fn w →
    ∃ z, Runs strict p r fn w z ∧ w.extendsHeap z

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  unfold check at ok
  cases points : p.actors.points <;> rw [points] at ok
  · cases ok
  rename_i ab
  obtain ⟨a,b⟩ := ab
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1,ok.1.2,?_⟩
  intro S r fn w realm
  have good := TemporalUnitOrder.both points
  obtain ⟨i,j,u,setup,wu⟩ := TemporalUnitOrder.install r w good
  have here : Live r (site a p.since) u := by
    rw [site,good.family.1]
    exact realm.active.preserved wu
  obtain ⟨d,proof⟩ := Wide.result ok.2
  have pair : Pair r u a b i j := setup.2.2
  obtain ⟨k,v,call,uv⟩ := TemporalResolution.call strict here (realm.object.more wu)
    pair good.valid.2 proof.difference
  have wv := World.append wu uv
  obtain ⟨z,further,vz⟩ := follow strict (realm.duration.more wv) call.result proof.remaining
  exact ⟨_,⟨_,_,_,_,_,_,_,_,setup,proof,call,further⟩,World.append wv vz⟩

theorem realized {p strict} (h : Verified strict p) :
    ∃ r fn, ∃ w z : World Unit, Global r p.address fn w ∧ Runs strict p r fn w z ∧
      w.extendsHeap z := by
  have live := Example.possible p.address h.2.1
  obtain ⟨z,run,ext⟩ := h.2.2 _ _ _ _ live
  exact ⟨_,_,_,_,live,run,ext⟩

end JsProof.Test262.TemporalWide
