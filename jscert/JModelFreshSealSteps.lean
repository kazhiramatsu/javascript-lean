import JModelFreshSealWalk

/-! The time of the own-keys observation is pinned by the first
state change, including when the receiver and target differ. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SealedFresh
open Test262.FreshSeal
open Objects (Heap ObjectId Object Key)
open Objects.Integrity (Ops ordinary fixed close protect restrict)
open Objects.Integrity.Fresh (Seals post frame resulting)
open ProxyCommit (Stage stage)
open Flow.Integrity (Methods Models visit run operate)
open Flow.Linear (machine)
variable {S : Type} {i target : ObjectId} {o : Object} {p : Product}
  {ops : Ops S} {m : Methods S _root_.Empty _root_.Empty} {h t u : Heap S}
open ProxyKeySequence (executed started)

structure Steps (m : Methods S _root_.Empty _root_.Empty) (h : Heap S)
    (i target : ObjectId) (o : Object) : Prop where
  before : h.node target = some o
  stopAdding : Stage (m.prevent i) h true (closed h target o)
  keys : Stage (m.keys i) (closed h target o) o.ownKeys (closed h target o)
  restricts : Restricts m i (closed h target o) o.ownKeys (post h target o)
  returns : Stage (operate m (.object i) (.set .sealed)) h (.object i) (post h target o)

theorem steps (ok : Models machine m ops) (fit : Fits p ops h i target o) :
    Seals ops h i target o ↔ Steps m h i target o := by
  constructor
  · intro sealedHeap
    have before := before_walk fit
    have prevented := (ok.prevent i).mpr before.prevent
    have keys := (ok.keys i).mpr before.keys
    obtain (⟨_,bad⟩|⟨a,ks,u,first,seen,tail⟩) :=
      started.mp ((executed ok).mpr sealedHeap.steps)
    · cases bad
    · have stop : Stage (m.prevent i) h true a := first
      have ea := (Flow.Linear.runs_iff.mp (stage.mp stop)).symm.trans
        (Flow.Linear.runs_iff.mp prevented)
      cases Option.some.inj ea
      have ek := (Flow.Linear.runs_iff.mp (stage.mp seen)).symm.trans
        (Flow.Linear.runs_iff.mp keys)
      cases Option.some.inj ek
      exact ⟨sealedHeap.before,stage.mpr prevented,stage.mpr keys,ordered.mp tail,
        stage.mpr ((Flow.Integrity.operate_iff ok _ _).mpr sealedHeap.returns)⟩
  · intro path
    refine ⟨path.before,(executed ok).mp (started.mpr ?_),
      (Flow.Integrity.operate_iff ok _ _).mp (stage.mp path.returns)⟩
    exact .inr ⟨_,_,_,path.stopAdding,path.keys,ordered.mpr path.restricts⟩

end JsProof.JSCert.Registered.SealedFresh
