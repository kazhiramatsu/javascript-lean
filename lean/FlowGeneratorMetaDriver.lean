import FlowGeneratorMetaCommand
import FlowClassEvents

/-! Preserve command boundaries, including commands without assertions,
    and retain the heap passed to every subsequent command. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (Ran)
open Flow.Linear (expansion)
open Flow.VM (Trace start)

def compile (cs : List Command) : Code (List (List Event)) := Flow.Events.compile command cs

def driver (cs : List Command) : Code (List Event) :=
  (compile cs).bind fun chunks => .done chunks.flatten

variable {h t : World} {cs ds : List Command} {chunks : List (List Event)} {log : List Event}

theorem chunk_count (run : Runs machine (compile cs) h chunks t) :
    chunks.length = cs.length := Flow.Events.length run

theorem append :
    Runs machine (compile (cs ++ ds)) h chunks t ↔
      ∃ first mid last, Runs machine (compile cs) h first mid ∧
        Runs machine (compile ds) mid last t ∧ chunks = first ++ last :=
  Flow.Events.append

theorem trace_append :
    Trace expansion (start (compile (cs ++ ds)) h) (start (.done chunks) t) ↔
      ∃ first mid last,
        Trace expansion (start (compile cs) h) (start (.done first) mid) ∧
        Trace expansion (start (compile ds) mid) (start (.done last) t) ∧
        chunks = first ++ last :=
  Flow.Events.trace_append

theorem driver_chunks : Runs machine (driver cs) h log t ↔
    ∃ parts, Runs machine (compile cs) h parts t ∧ log = parts.flatten := by
  rw [driver,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,left,right⟩
    cases right
    exact ⟨_,left,rfl⟩
  · rintro ⟨_,left,rfl⟩
    exact ⟨_,_,left,.done⟩

theorem flatten (run : Runs machine (compile cs) h chunks t) :
    Ran h cs (chunks.flatten,t) := by
  induction cs generalizing h chunks with
  | nil => cases run; exact .done
  | cons c cs ih =>
    obtain ⟨events,mid,tail,one,rest,rfl⟩ := Flow.Events.cons.mp run
    exact .more (command_iff.mp one) (ih rest)

theorem segment {r : List Event × World} (run : Ran h cs r) :
    ∃ parts, Runs machine (compile cs) h parts r.2 ∧ r.1 = parts.flatten := by
  induction run with
  | done => exact ⟨[],.done,rfl⟩
  | more one _ ih =>
    obtain ⟨tail,rest,log⟩ := ih
    exact ⟨_,Flow.Events.cons.mpr ⟨_,_,_,command_iff.mpr one,rest,rfl⟩,
      congrArg (List.append _) log⟩

theorem driver_iff : Runs machine (driver cs) h log t ↔ Ran h cs (log,t) := by
  rw [driver_chunks]
  constructor
  · rintro ⟨_,run,rfl⟩
    exact flatten run
  · exact fun run => segment run

theorem driver_append :
    Runs machine (driver (cs ++ ds)) h log t ↔
      ∃ first mid last, Runs machine (driver cs) h first mid ∧
        Runs machine (driver ds) mid last t ∧ log = first ++ last := by
  constructor
  · intro run
    obtain ⟨parts,all,rfl⟩ := driver_chunks.mp run
    obtain ⟨left,_,right,one,two,rfl⟩ := append.mp all
    exact ⟨_,_,_,driver_chunks.mpr ⟨_,one,rfl⟩,driver_chunks.mpr ⟨_,two,rfl⟩,
      List.flatten_append⟩
  · rintro ⟨_,_,_,first,last,rfl⟩
    obtain ⟨left,one,rfl⟩ := driver_chunks.mp first
    obtain ⟨right,two,rfl⟩ := driver_chunks.mp last
    exact driver_chunks.mpr ⟨_,append.mpr ⟨_,_,_,one,two,rfl⟩,List.flatten_append.symm⟩

theorem driver_count (run : Runs machine (driver cs) h log t) :
    log.length = (cs.filter Command.observes).length := (driver_iff.mp run).count

theorem driver_unique {other : List Event} {u : World}
    (first : Runs machine (driver cs) h log t)
    (second : Runs machine (driver cs) h other u) : (log,t) = (other,u) :=
  (driver_iff.mp first).unique (driver_iff.mp second)

end JsProof.Test262.GeneratorMetaComposition
