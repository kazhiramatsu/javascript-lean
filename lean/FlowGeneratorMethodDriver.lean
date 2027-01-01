import FlowGeneratorMethodCommand
import FlowClassEvents

/-!
Preserve one segment per command, including empty segments for declarations.
Concatenation of the segments yields the public Test262 event sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Command Event Report Ran SafeRun)
open Flow.VM (Trace start)

def compile (cs : List Command) : Task (List (List Event)) := Flow.Events.compile command cs

def driver (cs : List Command) : Task (List Event) :=
  (compile cs).bind fun chunks => .done chunks.flatten

variable {h t : Memory} {cs ds : List Command} {chunks : List (List Event)} {log : List Event}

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
    Ran h cs ⟨t,chunks.flatten⟩ := by
  induction cs generalizing h chunks with
  | nil => cases run; exact .nil
  | cons c cs ih =>
    obtain ⟨events,mid,tail,one,rest,rfl⟩ := Flow.Events.cons.mp run
    exact .cons (step one) (ih rest)

theorem segment {r : Report} (run : Ran h cs r) :
    ∃ parts, Runs machine (compile cs) h parts r.memory ∧ r.events = parts.flatten := by
  induction run with
  | nil => exact ⟨[],.done,rfl⟩
  | cons one _ ih =>
    obtain ⟨tail,rest,log⟩ := ih
    exact ⟨_,Flow.Events.cons.mpr ⟨_,_,_,execute_step one,rest,rfl⟩,congrArg (List.append _) log⟩

theorem driver_iff : Runs machine (driver cs) h log t ↔ Ran h cs ⟨t,log⟩ := by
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

theorem driver_safe (clean : h.Clean) (run : Runs machine (driver cs) h log t) :
    SafeRun h cs ⟨t,log⟩ ∧ t.Clean := (driver_iff.mp run).safe clean

end JsProof.Test262.GeneratorMethodComposition
