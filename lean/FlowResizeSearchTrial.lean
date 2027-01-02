import FlowResizeLocateHooks
import FlowResizeCoercion
import Test262IteratorSearch

/-! Searches with a callback argument snapshot the length before
conversion. The visit proof uses the post-conversion image and the
pre-conversion window, retaining the exact final heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSearch
open IteratorResizeCallback (Memory State)
open IteratorResize (Image owner extent)
open IteratorSearch (Case Ready entry start update Searched)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Trail Visits answer)
open Objects.Assign (lengthKey)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {c : Case} {before after b : Block}
  {left right z : Trail State} {t : Memory}

def methods (c : Case) (e : Element) : Flow.IndexSearch.Methods State Empty Empty :=
  {ResizeLocate.hooks c.plan (format e).big with convert := ResizeAt.convert c.change}

theorem models (c : Case) (e : Element) :
    Flow.IndexSearch.Models machine (methods c e) (c.ops (format e).big) := by
  have base := ResizeLocate.models c.plan (format e).big
  exact ⟨base.box,base.get,base.has,ResizeAt.convert_iff c.change⟩

theorem bounded (ready : Ready c) (ok : Searched c e le last b z) : z.keys.length ≤ 8 := by
  let w := (c.selection (format e).big last).window
  have bound : z.keys.length ≤ w.count - 0 := ok.traversal.bound
  rw [Nat.sub_zero] at bound
  have len : z.keys.length ≤ w.length := Nat.le_trans bound (Nat.sub_le ..)
  have captured : w.length = c.size := IteratorSearch.captured ..
  rw [captured] at len
  exact Nat.le_trans len ready.small

def trial (c : Case) (e : Element) (last : Bool) : Code Memory (Trail State) :=
  let big := (format e).big
  (Flow.IndexSearch.run (methods c e) (c.ops big) (c.request big last) 8).bind fun z =>
    require (z.result.map (answer (c.assertion last).method) =
      .normal (.primitive (c.assertion last).expected)) (.done z)

theorem trial_iff (ready : Ready c) (image : Image e le (c.plan.atState (entry last).extra) b) :
    Trace (trial c e last) start z t ↔ Searched c e le last b z ∧ z.heap = t := by
  rw [Trace,Flow.VM.execution_iff,trial]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,h,ran,ok⟩
    obtain ⟨hit,ret⟩ := require_iff.mp ok
    cases ret
    obtain ⟨execution,_,heap⟩ := (Flow.IndexSearch.visits (models ..)).mp
      (Flow.VM.execution_iff.mpr ran)
    have walked : Visits (c.selection (format e).big last) (entry last) 0 z := by
      cases execution with
      | typeError prep | thrown prep => rw [IteratorSearch.prepared ready] at prep;cases prep
      | ready prep visits => rw [IteratorSearch.prepared ready] at prep;cases prep;exact visits
    have stable := IteratorSearch.snapshot (last:=last) ready image
    exact ⟨⟨execution,walked,stable,walked.schedule,walked.unchanged stable,hit⟩,heap⟩
  · rintro ⟨ok,rfl⟩
    have ran := (Flow.IndexSearch.visits (models ..)).mpr ⟨ok.execution,bounded ready ok,rfl⟩
    exact ⟨_,_,Flow.VM.execution_iff.mp ran,require_iff.mpr ⟨ok.result,.done⟩⟩

end JsProof.Test262.ResizeSearch
