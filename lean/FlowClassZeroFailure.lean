import FlowClassZeroGetter

/-! A genuinely unavailable getter uses the specified undefined sentinel, which cannot satisfy a script assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpZero.ZeroFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpClosures (localVar write Reply unsupported)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpMatch.AccessFlow (path_effect resolves assign assign_effect assigned)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey lastKey execKey)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringMatchIterator (builtinExec)
variable {h t : World} {s : Text} {c : Context} {p : Program}
  {i : ObjectId} {e : Effect} {v : V}

def missing : OutcomeCode V := .done (.throwValue .undef)

def getterBody (i : ObjectId) : Plan → List V → OutcomeCode V
  | .once e _,[] => Flow.Linear.onBlocked (getResult i e) missing
  | _,_ => missing

theorem body_effect (i b args h) :
    effect (getterBody i b args) h = some
      (match b,args with
      | .once e _,[] => (access i e h).getD (unsupported h)
      | _,_ => unsupported h) := by
  cases b with
  | direct => cases args <;> rfl
  | once e s =>
    cases args with
    | cons => rfl
    | nil =>
      rw [getterBody,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,result_effect]
      dsimp only
      cases access i e h <;> rfl

theorem cannot_accept (expected) (h : World) :
    ¬ ∃ t, Runs machine (RegExpProtocol.ProtocolFlow.observe expected (.throwValue .undef)) h () t := by
  rintro ⟨_,seen⟩
  have no := RegExpProtocol.ProtocolFlow.observe_iff.mp seen
  cases no with
  | raised accepted => cases accepted

end JsProof.Test262.RegExpZero.ZeroFlow
