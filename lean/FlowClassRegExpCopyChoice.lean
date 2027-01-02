import FlowClassRegExpCopyPath

/-! The argument of a second constructor is evaluated after looking
    up the callee and creating the first regular expression. The same
    routing handles call identity and a new allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open RegExpDispatch (Mode Choice)

def name : Plan Unit := heapCell.embed (RegExpMatch.AccessFlow.check ctorName)

theorem name_iff {r t} : Runs machine name r () t ↔ ctorName.Read r.heap ∧ t = r := by
  rw [name,heapCell.frame]
  constructor
  · rintro ⟨h,got,rfl⟩
    obtain ⟨hit,eq⟩ := (check_effect ..).run.mp got
    rw [eq]
    exact ⟨checked.mp hit,rfl⟩
  rintro ⟨found,rfl⟩
  exact ⟨_,(check_effect ..).run.mpr ⟨checked.mpr found,rfl⟩,rfl⟩

def Represents (a : Code Unit) (seen : World → Prop) : Prop :=
  ∀ {h t}, Runs machine a h () t ↔ seen h ∧ t = h

def choose (a : Code Unit) (mode : Mode) (i : ObjectId) (s : Text) (flags : V) :
    Plan (Objects.Completion Choice) :=
  name.bind fun _ => (heapCell.embed a).bind fun _ => .read fun r =>
    heapCell.embed (dispatch r.scope i s mode flags)

theorem choose_iff {a seen mode i s flags c r result t} (arg : Represents a seen)
    (picked : RegExpDispatch.Ran (operations r.scope i s) (original r.scope)
      mode r.heap i flags (.normal c,r.heap)) :
    Runs machine (choose a mode i s flags) r result t ↔
      ctorName.Read r.heap ∧ seen r.heap ∧ result = .normal c ∧ t = r := by
  rw [choose,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨found,start⟩ := name_iff.mp first
    rw [start] at rest
    obtain ⟨_,_,given,later⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,ran,rfl⟩ := heapCell.frame.mp given
    obtain ⟨good,eq⟩ := arg.mp ran
    rw [eq] at later
    change Runs machine (Flow.Plan.read _) r result t at later
    rw [Runs.read_iff,heapCell.frame] at later
    obtain ⟨h,hit,rfl⟩ := later
    have same := RegExpDispatch.unique (dispatch_iff.mp hit) picked
    have both := Prod.mk.inj same
    exact ⟨found,good,both.1,by rw [both.2];rfl⟩
  rintro ⟨found,good,rfl,rfl⟩
  exact ⟨_,_,name_iff.mpr ⟨found,rfl⟩,.bind
    (heapCell.frame.mpr ⟨_,arg.mpr ⟨good,rfl⟩,rfl⟩)
    (.read (heapCell.frame.mpr ⟨_,dispatch_iff.mpr picked,rfl⟩))⟩

end JsProof.Test262.RegExpCopy.CopyFlow
