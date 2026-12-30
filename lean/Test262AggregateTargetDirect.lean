import Test262AggregateTargetBuild
import ObjectHasInstanceWalk

/-!
The direct call selects the active aggregate constructor. It creates the same result as construction for any supported message and initial heap. Instanceof reads the constructor's prototype and walks the actual result object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)

def active (newTarget : Option ObjectId) : ObjectId := newTarget.getD ctor

def parentOf (h : Store) (i : ObjectId) :=
  (h.node i).map fun o => (Objects.Completion.normal o.prototype,h)

def instanceOps : HasInstance.Ops (List ObjectId) where
  callable _ i := decide (i = ctor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get noGetters h i prototypeKey (.object i) 1
  walk h i q := HasInstance.follow parentOf q 1 h i

theorem member {h : Store} (ok : Ready h) (found : h.node i = some (ErrorRender.make p m |>.put
    errorsKey (hidden (.object j)))) :
    HasInstance.run instanceOps h (.object ctor) (.object i) = some (.normal true,h) := by
  have inherited : parentOf h i = some (.normal (some p),h) := by
    rw [parentOf,found];rfl
  refine HasInstance.run_iff.mpr ?_
  change ∃ first, instanceOps.prototype h ctor = some first ∧
    HasInstance.Continued instanceOps i first (.normal true,h)
  refine ⟨_,get_iff.mp (ok.proto .here .aggregate noGetters),.walked ?_⟩
  change HasInstance.follow parentOf p 1 h i = _
  rw [HasInstance.follow,inherited];rfl

def Direct (h : Store) (nt : Option ObjectId) (m : AggregateFields.Message) :=
  let t := AggregateFields.result h m
  let i := AggregateFields.id h m
  active nt = ctor ∧ AggregateFields.Copied h m ∧
  Lineage.direct t i = some (.normal (.object p),t) ∧
  HasInstance.run instanceOps t (.object ctor) (.object i) = some (.normal true,t)

theorem direct {h : Store} (ok : Ready h) {m : AggregateFields.Message}
    (good : m.good = true) (nt : Option ObjectId) (here : active nt = ctor) : Direct h nt m := by
  have done := AggregateFields.copy ok good
  exact ⟨here,done,Lineage.direct_iff.mpr ⟨_,done.node,rfl⟩,member done.valid done.node⟩

theorem call_construct {h : Store} (ok : Ready h) {m : AggregateFields.Message}
    (good : m.good = true) : Direct h none m ∧ Direct h (some ctor) m :=
  ⟨direct ok good _ rfl,direct ok good _ rfl⟩

theorem default_invariant (v : V) (ok : ∀ i, v ≠ .object i) :
    choose v = p := choose_iff.mpr (.fallback ok (FunctionOrigin.realm_iff.mp rfl))

end JsProof.Test262.AggregateTarget
