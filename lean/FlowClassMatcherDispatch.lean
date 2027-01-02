import FlowClassMatcherLog

/-! Object patterns select the same protocol branch in both editions.
    A successful observation preserves the exact state returned by the hook. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMatcher.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V OutcomeCode)
open StringFlags (Scope Realm prototype)
open StringFlags.FlagFlow (handler handles lookup_iff probe probe_iff allocation)
open RegExpContext.ContextFlow (Plan heapCell allocate)

def send (ed : Strings.Protocol.Edition) (p : Script) (i : ObjectId) (sc : Scope) : Code Unit :=
  (Flow.StringProtocol.run ed (table sc) (ops sc) (p.input i)).bind (inspect p i)

theorem send_iff {ed p i r t} :
    Runs machine (send ed p i r.scope) r.heap () t ↔ Recorded p i r t := by
  rw [send,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨out,u,invoke,seen⟩
    obtain ⟨ok,rfl⟩ := (inspect_effect ..).run.mp seen
    apply recorded (out := (out,t)) _ ok
    have hit := (Flow.StringProtocol.run_iff (models _) ed (p.input i)).mp invoke
    cases ed with
    | es2025 => exact hit
    | tc39_3009 =>
      rw [Strings.Protocol.object_agreement (show (p.input i).pattern = .object i from rfl)]
      exact hit
  intro event
  exact ⟨_,_,(Flow.StringProtocol.executed (models _)).mpr (event.dispatched ed),
    (inspect_effect ..).run.mpr ⟨accepts event,rfl⟩⟩

def dispatch (ed : Strings.Protocol.Edition) (p : Script) (i : ObjectId) : Plan Unit :=
  .read fun r => heapCell.embed (send ed p i r.scope)

theorem dispatch_iff {ed p i r u} :
    Runs machine (dispatch ed p i) r () u ↔ Recorded p i r u.heap ∧ u.scope = r.scope := by
  rw [dispatch,Flow.Runs.read_iff,heapCell.frame]
  constructor
  · rintro ⟨_,hit,rfl⟩
    exact ⟨send_iff.mp hit,rfl⟩
  rintro ⟨record,eq⟩
  refine ⟨_,send_iff.mpr record,?_⟩
  change Realm.mk u.heap r.scope = u
  rw [← eq]

end JsProof.Test262.StringMatcher.MatcherFlow
