import FlowClassPlainReceiver
import FlowClassPlainOffer

/-! From global declarations to the exact receiver and both operands.
    Resolve .replace before either argument is evaluated. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

open StringPatternBorrow.BorrowFlow (lookup_iff)

def entry (p : Program) : Code Invocation :=
  (startPlan p.replacement).bind fun _ =>
    (subject p.receiver).bind fun f =>
      (StringPatternBorrow.BorrowFlow.lookup f .replace).bind fun _ =>
        (pattern p.search).bind fun q =>
          (replacement p.replacement).bind fun v => .done ⟨f.receiver,q,v⟩

theorem entry_iff {p x b} : Runs machine (entry p) initial x b ↔ Prepared p x b := by
  rw [entry,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,h,start,next⟩
    obtain ⟨f,t,recv,next⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨_,u,read,next⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨_,a,q,next⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨_,_,v,done⟩ := Flow.Runs.bind_iff.mp next
    cases done
    exact ⟨h,f,t,u,a,start_iff.mp start,subject_iff.mp recv,lookup_iff.mp read,
      pattern_iff.mp q,replacement_iff.mp v,rfl⟩
  rintro ⟨h,f,t,u,a,start,recv,read,q,v,self⟩
  refine ⟨(),h,start_iff.mpr start,.bind (subject_iff.mpr recv)
    (.bind (lookup_iff.mpr read) (.bind (pattern_iff.mpr q) (.bind (replacement_iff.mpr v) ?_)))⟩
  rw [← self]
  exact .done

theorem entry_exact {p x b} :
    Runs machine (entry p) initial x b ↔ prepare p = some (x,b) :=
  entry_iff.trans prepared_iff

end JsProof.Test262.StringReplacePlain.PlainFlow
