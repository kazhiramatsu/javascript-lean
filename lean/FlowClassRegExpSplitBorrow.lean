import FlowClassRegExpPartsObserve
import Test262RegExpSplitBorrow

/-! Borrow the intrinsic via the lookup chain, preserving receiver
    and primitive operands. The same plan accepts any registered species. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitBorrow.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World State)
open StringScripts.StringFlow (Code)
open RegExpMatch.AccessFlow (path path_effect resolves)
open RegExpParts.PartsFlow (applyPlan apply_iff)
open RegExpSplitRealm (loan)

def request (m : Flow.SplitSchedule.Table State Empty Empty)
    (lib : RegExpSplit.Ops State) (i : ObjectId) (r : Request) : Code Unit :=
  (path loan).bind fun _ =>
    applyPlan m lib (.object i) (.primitive r.arg) (.primitive r.limit) r.expected

theorem request_iff {lib : RegExpSplit.Ops State} {m i r h t}
    (ok : Flow.SplitSchedule.Valid machine m lib) (proto : lib.prototype = 1) :
    Runs machine (request m lib i r) h () t ↔ Ran lib h i r t := by
  rw [request,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,found,hit⟩
    obtain ⟨seen,eq⟩ := (path_effect ..).run.mp found
    subst u
    exact ⟨resolves.mp seen,(apply_iff ok proto).mp hit⟩
  rintro ⟨read,seen⟩
  exact ⟨(),h,(path_effect ..).run.mpr ⟨resolves.mpr read,rfl⟩,(apply_iff ok proto).mpr seen⟩

end JsProof.Test262.RegExpSplitBorrow.BorrowFlow
