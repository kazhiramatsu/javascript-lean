import FlowTypedDefineResizeKey

/-! When the write succeeds, compare the concrete bytes on the
resulting view. Enforce maximum preservation on that block, even
though the original write observation projects this field away. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineResizeComposition
open TypedViewPlan TypedViewComposition TypedDefineResize
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff snapshot snapshot_iff)
variable {e : Element} {le : Bool} {b c : Block} {i n : Nat}
  {p : TypedDefineResize.Program} {a : Case}
open TypedSetStoreComposition (assertResult assert_iff)
open TypedViewWrite (sample)
open Flow.Linear (isolate isolate_iff)
open Flow (Runs)
variable {g : Goal} {u : Block}

def finish (a : Case) (e : Element) (le : Bool) : Goal → Code Block Unit
  | .raises true =>
    assertResult (commit a.site.name a.site.region e le a.index a.value) .typeError
  | .raises false => .blocked "unsupported error"
  | .returns values =>
    (assertResult (commit a.site.name a.site.region e le a.index a.value)
      (.normal (.object a.site.name.index))).bind fun _ =>
    .read fun c =>
      (isolate () (observe (sample a.site.name a.site.region e le c) values)).bind
        fun _ => .done ()

def Answer (a : Case) (e : Element) (le : Bool) (b : Block) : Goal → Block → Prop
  | .raises true,c =>
    Changed a.site.name a.site.region e le b a.index a.value false b ∧ c = b
  | .raises false,_ => False
  | .returns values,c =>
    Changed a.site.name a.site.region e le b a.index a.value true c ∧
    c.maximum = b.maximum ∧ (a.site.region.offset+a.index+1)*e.bytes ≤ b.size ∧
    Trace (observe (sample a.site.name a.site.region e le c) values) () () ()

theorem answer_iff : (∃ c, Answer a e le b g c) ↔ Completed a e le b g := by
  constructor
  · rintro ⟨c,ans⟩
    cases g with
    | raises yes =>
      cases yes with
      | false => exact False.elim ans
      | true => exact .denied (changed_iff.mp ans.1)
    | returns values =>
      exact .written (changed_iff.mp ans.1) ans.2.2.1 (observed_iff.mp ans.2.2.2)
  · intro ok
    cases ok with
    | denied ran => exact ⟨_,changed_iff.mpr ran,rfl⟩
    | @written c values ran room seen =>
      exact ⟨preserve b c,preserve_iff.mpr (changed_iff.mpr ran),rfl,room,observed_iff.mpr seen⟩

theorem answered (ok : Answer a e le b g c) : Trace (finish a e le g) b () c := by
  cases g with
  | raises yes =>
    cases yes with
    | false => exact False.elim ok
    | true =>
      obtain ⟨step,rfl⟩ := ok
      exact assert_iff.mpr (committed step)
  | returns values =>
    obtain ⟨step,cap,_,seen⟩ := ok
    have same : preserve b c = c := by rw [preserve,← cap]
    have wrote := assert_iff.mpr ((commit_iff step).mpr ⟨rfl,same⟩)
    rw [finish,Trace,Flow.VM.execution_iff,Runs.bind_iff]
    exact ⟨(),c,Flow.VM.execution_iff.mp wrote,.read (Runs.bind_iff.mpr
      ⟨((),()),c,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp seen,rfl⟩,.done⟩)⟩

end JsProof.Test262.TypedDefineResizeComposition
