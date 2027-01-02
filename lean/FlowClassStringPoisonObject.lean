import FlowClassStringPoisonMember

/-! Construct an ordinary object in the current heap or a validated
    literal with its own slots. The frame's monitor and names survive both. -/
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

def loadPlan : Literal → ProgramCode ObjectId
  | .regexp rx => (expectTrue rx.valid).bind fun _ =>
    realm.embed (RegExpContext.ContextFlow.allocate rx.codes)
  | .ordinary items => (heap.embed (allocate (proto 0))).bind fun i =>
    (entries i items).bind fun _ => .done i

theorem load_iff {s a i t} : Flow.Runs machine (loadPlan a) s i t ↔ Loaded s a i t := by
  constructor
  · intro ran
    cases a with
    | regexp rx =>
      obtain ⟨_,_,test,inside⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨valid,rfl⟩ := (Confirms.test ..).run.mp test
      obtain ⟨_,made,rfl⟩ := realm.frame.mp inside
      exact .regexp valid (allocation.mp made)
    | ordinary =>
      obtain ⟨_,_,fresh,rest⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨_,_,filled,done⟩ := Flow.Runs.bind_iff.mp rest
      cases done
      obtain ⟨h,made,rfl⟩ := heap.frame.mp fresh
      have eq : reserve s = (i,h) := Option.some.inj (Flow.Linear.runs_iff.mp made)
      have before := s.heap.allocate_fresh (proto 0)
      have after := s.heap.node_allocate (proto 0)
      rw [reserve] at eq
      rw [eq] at before after
      exact .ordinary eq before after (entries_iff.mp filled)
  intro ready
  cases ready with
  | regexp valid slots =>
    exact .bind ((Confirms.test ..).run.mpr ⟨valid,rfl⟩)
      (realm.frame.mpr ⟨_,allocation.mpr slots,rfl⟩)
  | ordinary fresh _ _ fields =>
    exact .bind (heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr (congrArg some fresh),rfl⟩)
      (.bind (entries_iff.mpr fields) .done)

end JsProof.Test262.StringPoison.PoisonFlow
