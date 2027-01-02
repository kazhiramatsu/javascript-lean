import FlowClassPlainInvoke

/-! Run the two protocols from one prepared heap. Keep the ES2025
    post-state live, and retain the alternate heap in its own result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def sessions (x : Invocation) (s : Text) : Code (ResultTrace × ResultTrace) :=
  .read fun h =>
    (run .es2025 x).bind fun before =>
      (Flow.Linear.isolate h (run .tc39_3009 x)).bind fun other => accept s before other.1

theorem sessions_iff {x s h before after t} :
    Runs machine (sessions x s) h (before,after) t ↔
      Invoked .es2025 x h before ∧ Invoked .tc39_3009 x h after ∧
      agrees s before after ∧ before.heap = t := by
  rw [sessions,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,actual,nxt⟩
    obtain ⟨⟨b,_⟩,v,alternate,compared⟩ := Flow.Runs.bind_iff.mp nxt
    obtain ⟨other,eq⟩ := Flow.Linear.isolate_iff.mp alternate
    obtain ⟨ok,pair,final⟩ := accept_iff.mp compared
    cases pair
    exact ⟨(run_iff.mp actual).1,(run_iff.mp other).1,ok,
      (run_iff.mp actual).2.trans (eq.trans final.symm)⟩
  rintro ⟨actual,other,ok,rfl⟩
  exact ⟨before,_,run_iff.mpr ⟨actual,rfl⟩,
    .bind (Flow.Linear.isolate_iff.mpr ⟨run_iff.mpr ⟨other,rfl⟩,rfl⟩)
      (accept_iff.mpr ⟨ok,rfl,rfl⟩)⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
