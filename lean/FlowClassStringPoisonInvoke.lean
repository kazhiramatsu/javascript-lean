import FlowClassStringPoisonWrite

/-! Run the protocol on the same object as receiver and replacement.
    Require the monitor both before and after the call and test the
    expected exception in the post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

def invokePlan (name : String) (e : Expected) : ProgramCode Unit :=
  watch.bind fun _ => .read fun s => fetch s.poison fun p => fetch (s.ref name) fun i =>
    (heap.embed (Flow.StringProtocol.run .es2025 (table s) (ops s) (request p i))).bind fun out =>
      watch.bind fun _ => (heap.embed (expect e out)).bind fun _ => .read fun t =>
        expectTrue (decide (t.heap.extra.count "called" ≤ 9007199254740991))

theorem invoked_iff {s name e t} :
    Flow.Runs machine (invokePlan name e) s () t ↔ Invoked s name e t := by
  rw [invokePlan,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,monitored,start⟩
    obtain ⟨before,rfl⟩ := watch_iff.mp monitored
    obtain ⟨p,first,next⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp start)
    obtain ⟨i,second,exec⟩ := fetch_iff.mp next
    obtain ⟨result,_,run,rest⟩ := Flow.Runs.bind_iff.mp exec
    obtain ⟨h,called,rfl⟩ := heap.frame.mp run
    obtain ⟨_,_,watched,observe⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨after,rfl⟩ := watch_iff.mp watched
    obtain ⟨_,_,check,last⟩ := Flow.Runs.bind_iff.mp observe
    obtain ⟨_,tested,rfl⟩ := heap.frame.mp check
    obtain ⟨seen,rfl⟩ := expect_iff.mp tested
    rw [Flow.Runs.read_iff] at last
    obtain ⟨bound,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨before,after,of_decide_eq_true bound,p,i,(result,_),first,second,
      (Flow.StringProtocol.executed (models _)).mp called,seen,rfl⟩
  rintro ⟨before,after,bound,p,i,⟨c,h⟩,first,second,called,observed,rfl⟩
  exact ⟨_,_,watch_iff.mpr ⟨before,rfl⟩,Flow.Runs.read_iff.mpr (fetch_iff.mpr ⟨p,first,fetch_iff.mpr
    ⟨i,second,.bind (heap.frame.mpr ⟨h,(Flow.StringProtocol.executed (models _)).mpr called,rfl⟩)
      (.bind (watch_iff.mpr ⟨after,rfl⟩)
        (.bind (heap.frame.mpr ⟨_,expect_iff.mpr ⟨observed,rfl⟩,rfl⟩)
          (Flow.Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true bound,rfl⟩))))⟩⟩)⟩

end JsProof.Test262.StringPoison.PoisonFlow
