import JModelRequests
import FlowClassEscapeFile
import FlowClassDataFile
import FlowTlaFile
import FlowTlaKeyFile
import FlowTemporalIncrementFile

/-!
Retain the scanner cut of an escaped arguments object, the reflective
helper selection and the full async clock. Each module enters with
its own source and file format. The key program must also link.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem escaped_arguments :
    ArgumentEscape.Pass mode src ↔
      ∃ a b, Accepted sys s (FrameScan.lexCut a b) ArgumentEscape.parse mode src
        (fun p => ∃ t, ArgumentEscape.EscapeFlow.Traced mode p t) := by
  rw [← ArgumentEscape.EscapeFlow.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => accepted_iff.symm

theorem reflected_data {support} :
    ReflectData.Pass support mode src ↔
      Accepted sys s SearchScripts.lexAll ReflectData.parse mode src
        (fun p => ReflectData.obligation p = true ∧
          ∃ t, ReflectData.DataFlow.File mode support p t) := by
  rw [accepted_iff, ← ReflectData.DataFlow.pass_iff]
  constructor
  · rintro ⟨ts,p,t,l,r,used,ran⟩
    exact ⟨ts,p,l,r,used,t,ran⟩
  · rintro ⟨ts,p,l,r,used,t,ran⟩
    exact ⟨ts,p,t,l,r,used,ran⟩

theorem top_level_continuation :
    ModuleAwait.Pass src ↔
      Accepted sys s ModuleAwait.lexAll ModuleAwait.parse false src
        (fun p => ∃ t, TlaComposition.Trace p t) := by
  rw [accepted_iff, ← TlaComposition.pass_iff]
  constructor
  · rintro ⟨h,b,ts,p,t,eq,head,lex,read,trace⟩
    exact ⟨ts,p,⟨h,b,eq,head,lex⟩,read,t,trace⟩
  · rintro ⟨ts,p,⟨h,b,eq,head,lex⟩,read,t,trace⟩
    exact ⟨h,b,ts,p,t,eq,head,lex,read,trace⟩

theorem awaited_keys {files} :
    ModuleAwaitKeys.Pass files ↔
      ∃ f, Flow.Runs sys (entryFile files) s (f,[]) s ∧
        Modules.fileFormat f.name = some .javascript ∧
        Accepted sys s ModuleAwaitKeys.lexAll ModuleAwaitKeys.parse false f.source
          (fun p => Modules.Links (ModuleAwaitKeys.table f.name) f.name .ready ∧
            TlaKeyComposition.Trace p true) := by
  rw [← TlaKeyComposition.pass_iff]
  constructor
  · rintro ⟨f,h,b,ts,p,one,fmt,eq,head,lex,read,_,link,trace⟩
    exact ⟨f,entry_iff.mpr one,fmt,accepted_iff.mpr ⟨ts,p,⟨h,b,eq,head,lex⟩,read,link,trace⟩⟩
  · rintro ⟨f,one,fmt,ok⟩
    obtain ⟨ts,p,⟨h,b,eq,head,lex⟩,read,link,trace⟩ := accepted_iff.mp ok
    exact ⟨f,h,b,ts,p,entry_iff.mp one,fmt,eq,head,lex,read,ModuleAwaitKeys.parsed read,link,trace⟩

theorem temporal_increment :
    TemporalIncrement.Pass mode src ↔
      Accepted sys s TemporalIncrement.lexAll TemporalIncrement.parse mode src
        (TemporalIncrementComposition.File mode) := by
  rw [accepted_iff, ← TemporalIncrementComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
