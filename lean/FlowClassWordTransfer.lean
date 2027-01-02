import FlowClassWordCoerce

/-! Read the old lastIndex and initialize the slot of the fresh matcher, even at zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpContext.ContextFlow (Plan heapCell allocate)
open RegExpIterator (flags)
open RegExpIterator.CloneFlow (test accepted method located select selected observedFlags
  observed prepared prepared_run allocated)
open Strings.Composition (text)
open StringScripts (World getter proto)
open StringScripts.StringFlow (Code V fire fires)
variable {b : Binding} {s : Text} {g : Bool} {r : StringFlags.Realm}

def transfer (i j : ObjectId) : Plan Unit :=
  (test (fun _ => Flow.OrdinaryAccess.get fire i last (.object i) 1)
    (Objects.Value.primitive (.number .posZero))).bind fun _ =>
  let n := ArraySearch.toLength (ArraySearch.truncate .posZero)
  (expectTrue (decide (n = 0))).bind fun _ =>
  test (fun _ => Flow.OrdinaryAccess.set fire j last
    (.primitive (.number .posZero)) (.object j) 1) true

theorem transferred (ok : Reloaded b s g) :
    Runs machine (transfer (b.first g).1 (b.copy g).1) (b.copy g).2 () (b.copy g).2 := by
  rw [ok.cloneId]
  exact .bind (accepted ((Flow.OrdinaryAccess.get_iff fires ..).mpr
    (Objects.get_iff.mp ok.inputIndex)))
    (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.toLength,rfl⟩)
      (accepted ((Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp ok.assigned))))

end JsProof.Test262.RegExpWord.BindingFlow
