import FlowClassStringPatternWrite

/-! Both cursor observations refer to the same allocated expression.
    Global matches check for a final zero, while local matches check
    for the exact value retained across the entire operation list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternCursor.CursorFlow
open Objects
open Values (Text Number)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Query (Reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringPatternValues (Table Read last)
open StringPatternValues.ValueFlow (last_iff table table_iff read_exact commands rows_iff run_exact)
open RegExpExec (lastKey)
open RegExpMatch.AccessFlow (assign assign_effect assigned)

open StringPattern.PatternFlow (allocate allocate_iff)

def trial (bounded : Bool) (p : Program) (a : Table) : Code Unit :=
  (allocate p.regexp).bind fun r =>
  (update bounded r.context.id p.subject p.cursor).bind fun n =>
  (sample r.context.id n).bind fun _ =>
  (commands ⟨p.subject,some a,some r⟩ p.operations).bind fun _ =>
    sample r.context.id (target p n)

def CheckedTrial (bounded : Bool) (p : Program) (a : Table) (h out : World) :=
  ∃ r t n u, StringPattern.Created p.regexp h r t ∧
    Written t r.context.id p.subject p.cursor n u ∧ fits bounded n = true ∧
    Read u r.context.id lastKey (indexValue n) ∧
    StringPatternValues.Runs ⟨p.subject,some a,some r⟩ u p.operations out ∧
    Read out r.context.id lastKey (indexValue (target p n))

theorem trial_iff {bounded p a h out} :
    Flow.Runs machine (trial bounded p a) h () out ↔ CheckedTrial bounded p a h out := by
  rw [trial,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,t,fresh,rest⟩
    obtain ⟨n,u,write,after⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,_,before,tail⟩ := Flow.Runs.bind_iff.mp after
    obtain ⟨first,rfl⟩ := sample_iff.mp before
    obtain ⟨_,_,run,check⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨last,rfl⟩ := sample_iff.mp check
    obtain ⟨written,fit⟩ := update_iff.mp write
    exact ⟨r,t,n,_,allocate_iff.mp fresh,written,fit,first,rows_iff.mp run,last⟩
  rintro ⟨r,t,n,u,fresh,write,fit,first,ran,last⟩
  exact ⟨r,t,allocate_iff.mpr fresh,.bind (update_iff.mpr ⟨write,fit⟩)
    (.bind (sample_iff.mpr ⟨first,rfl⟩)
      (.bind (rows_iff.mpr ran) (sample_iff.mpr ⟨last,rfl⟩)))⟩

def Complete (p : Program) :=
  allowed p = true ∧ ∃ a h out, StringPatternValues.Allocated initial p.entries a h ∧
    Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (trial false p a) h) (Flow.VM.start (.done ()) out)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨inside,a,h,out,alloc,trace⟩
    obtain ⟨r,t,n,u,made,write,_,first,run,last⟩ := trial_iff.mp (Flow.VM.execution_iff.mp trace)
    exact ⟨inside,a,h,r,t,n,u,out,alloc,made,write,first,run,last⟩
  rintro ⟨inside,a,h,r,t,n,u,out,alloc,made,write,first,run,last⟩
  have fit := (update_iff.mp (write_iff.mpr write)).2
  exact ⟨inside,a,h,out,alloc,Flow.VM.execution_iff.mpr (trial_iff.mpr
    ⟨r,t,n,u,made,write,fit,first,run,last⟩)⟩

end JsProof.Test262.StringPatternCursor.CursorFlow
