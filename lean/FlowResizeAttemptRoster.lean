import FlowResizeAttemptDispatch
import FlowTypedOwnDirect

/-! Resolve the realm's resize function and run the numeric constructor
roster. Each new tracking view has three cells and its own declared
capacity, irrespective of Float16 support. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open TypedArrayResize (format)
open TypedArrayFamily (Family Features Visits)
open TypedViewLengthComposition (ExistsResize resize_iff)
open TypedResizeComposition (openView open_iff)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (required)
open IteratorResize (owner)
variable {e : Element} {limit : Nat} {p : IteratorAttempt.Program}

def Setup (p : IteratorAttempt.Program) :=
  ExistsResize ∧ (∀ x, p.setup.resizeType = some x → resizeType = some x) ∧
  3 ≤ p.setup.capacity ∧ p.setup.capacity ≤ 8 ∧
  0 < p.shrink.attempt.size ∧ p.shrink.attempt.size ≤ 3 ∧
  3 ≤ p.grow.attempt.size ∧ p.grow.attempt.size ≤ p.setup.capacity

theorem setup_iff : Setup p ↔ Ready p := by
  rw [Setup,resize_iff]
  exact ⟨fun ⟨i,a,l⟩ => ⟨i,a,l⟩,fun old => ⟨old.builtin,old.asserted,old.limits⟩⟩

def allocate (limit : Nat) (e : Element) : Code Unit Unit :=
  let block := freshBlock e limit
  require ((format e).big = false) <|
    assertResult (openView owner (tracking.view e) block) (tracking.record e block)

def Fit (e : Element) :=
  (tracking.view e).offset % e.bytes = 0 ∧ (tracking.view e).Fits (3*e.bytes)

theorem allocate_iff :
    Trace (allocate limit e) () () () ↔ (format e).big = false ∧ Fit e := by
  rw [allocate]
  dsimp only
  rw [required,assert_iff,open_iff,Objects.Resizable.create_iff]
  exact ⟨fun ⟨num,ok⟩ => ⟨num,ok.aligned,ok.fits⟩,
    fun ⟨num,align,fits⟩ => ⟨num,align,fits,rfl⟩⟩

def Roster (limit : Nat) (side : Element → Prop) :=
  TypedOwnComposition.Direct .numeric (allocate limit) side

theorem roster_iff {side goal : Element → Prop}
    (one : ∀ e, (((format e).big = false ∧ Fit e) ∧ side e) ↔ goal e) :
    Roster limit side ↔
      ∀ (flags : Features) half, flags.direct = [.passthrough] ∧
        Visits goal (Family.numeric.elements half) := by
  rw [Roster,TypedOwnComposition.direct_iff (goal:=goal)
    (fun e => (and_congr allocate_iff Iff.rfl).trans (one e))]
  exact ⟨fun ⟨all,run⟩ f h => ⟨all f,run h⟩,
    fun ok => ⟨fun f => (ok f false).1,fun h => (ok ⟨false,false,false⟩ h).2⟩⟩

end JsProof.Test262.ResizeAttempts
