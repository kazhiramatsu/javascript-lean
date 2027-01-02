import FlowClassStringFlagsFile
import FlowClassRegExpClosureObserve
import Test262StringPoison

/-! Distinguish the thrower attached to the protected argument from a
    normal method and an uncounted thrower. A normal user method can only
    return, block or throw an object, never the primitive poison text. -/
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

def dispatch (s : Frame) (fn self : V) (_ : List V) : OutcomeCode V :=
  match handler s fn with
  | some b => .read fun h =>
    .write (if b.tick then increment h else h) (.done (.throwValue (.primitive (.text b.reason))))
  | none => StringScripts.StringFlow.dispatch fn self

theorem dispatch_iff (s fn self args) :
    Flow.Effect.Implements machine (dispatch s fn self args) (fun h => call s h fn self args) := by
  intro h out t
  dsimp only [dispatch,call]
  cases handler s fn with
  | none => exact StringScripts.StringFlow.models.call fn self args
  | some => rw [Flow.Linear.runs_iff]; rfl

def table (s : Frame) : Flow.StringProtocol.Methods State :=
  {StringFlags.FlagFlow.table s.realm.scope (dispatch s) with
    strings.conversion.callable := callable s}

theorem models (s) : Flow.StringProtocol.Models (table s) (ops s) :=
  ⟨⟨⟨StringFlags.FlagFlow.lookup_iff _,fun _ _ => rfl,dispatch_iff s⟩,
      StringFlags.FlagFlow.probe_iff _⟩,fun _ _ => Flow.Effect.Implements.blocked _⟩

theorem ordinary {h : World} {i fn reason t} :
    StringScripts.call h fn (.object i) [] ≠ some (.throwValue (.primitive (.text reason)),t) := by
  intro hit
  rcases fn with _|j|_ <;> try solve | cases hit
  unfold StringScripts.call at hit
  cases user : StringScripts.user h j with
  | some b =>
    rw [user] at hit
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp hit
    cases x : b.exit with
    | raise => rw [x] at rest; cases rest
    | give e =>
      rw [x] at rest
      obtain ⟨⟨_,_⟩,_,last⟩ := Assign.bind_some_iff.mp rest
      cases last
  | none =>
    rw [user] at hit
    rcases j with _|_|_|_|_|_
    all_goals try solve | cases hit
    all_goals try solve |
      obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp hit
      cases done
    obtain ⟨⟨_,_⟩,_,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
    cases done

end JsProof.Test262.StringPoison.PoisonFlow
