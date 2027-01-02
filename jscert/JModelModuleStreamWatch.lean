import JModelModuleStreamBuffer
import FlowLinear

/-!
The consumer reads three independent request promises in order. Compare
the two normal values and the rejected string against an arbitrary
expected triple. Loader and consumer publication timings may differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamWatch
open Test262 Test262.DynamicStreams
open StreamBuffer (Buffer series)
open AsyncGeneratorQueue (Response)
open Flow (Runs)
open Flow.Linear (Code effect fetch machine)
variable {x y : Results} {mode : Producer} {t : Timing} {s : Buffer} {r : Response}

def atIndex (i : Nat) (early : Bool) : Code Buffer Response :=
  .read fun s => fetch (s.buffer.find i) fun reply =>
    fetch (observe reply i early) .done

theorem atIndex_eq {i : Nat} (early : Bool) (found : s.buffer.find i = some r) :
    effect (atIndex i early) s = some (r,s) := by
  rw [atIndex,effect,Flow.Linear.lookup,found,Option.bind_eq_bind,Option.bind_some,
    Flow.Linear.lookup,observed]
  rfl

def readValue (x : Results) (mode : Producer) (i : Nat) (early : Bool) :
    Code Buffer Values.Datum :=
  (atIndex i early).bind fun response => fetch (value x mode response) .done

theorem readValue_eq {i : Nat} {v : Values.Datum} (early : Bool)
    (found : s.buffer.find i = some r) (seen : value x mode r = some v) :
    effect (readValue x mode i early) s = some (v,s) := by
  rw [readValue,Flow.Linear.sequence,atIndex_eq early found,Option.bind_eq_bind,Option.bind_some,
    Flow.Linear.lookup,seen]
  rfl

def collect (x : Results) (mode : Producer) (t : Timing) : Code Buffer Results :=
  (readValue x mode 0 t.first).bind fun a =>
  (readValue x mode 1 t.second).bind fun b =>
  (atIndex 2 t.last).bind fun
  | .reject (.scalar (.text why)) => .done ⟨a,b,why⟩
  | _ => .blocked "expected a rejected string in the final response"

theorem collect_eq : effect (collect x mode t) (DynamicStreams.complete x mode) =
    some (x,DynamicStreams.complete x mode) := by
  let full := DynamicStreams.complete x mode
  have left : effect (readValue x mode 0 t.first) full = some (x.first,full) :=
    readValue_eq (r := expected x mode .first) _ rfl (by cases mode <;> rfl)
  have right : effect (readValue x mode 1 t.second) full = some (x.second,full) :=
    readValue_eq (r := expected x mode .second) _ rfl (by cases mode <;> rfl)
  have last : effect (atIndex 2 t.last) full = some (.reject x.error,full) :=
    atIndex_eq _ rfl
  rw [collect,Flow.Linear.sequence,left,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [Flow.Linear.sequence,right,Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [Flow.Linear.sequence,last]
  rfl

def Checked (x : Results) (mode : Producer) (schedule : Schedule) (wanted : Results) :=
  ∃ s got, Runs machine (series x mode schedule.loader) ({},()) () (s,()) ∧
    Runs machine (collect x mode schedule.consumer) s got s ∧ checks got wanted = true

theorem checked_iff {schedule} : Checked x mode schedule y ↔
    inspect x mode schedule y = some true := by
  rw [inspection]
  constructor
  · rintro ⟨s,got,started,ran,ok⟩
    rw [(StreamBuffer.drained started).1,Flow.Linear.runs_iff,collect_eq] at ran
    cases ran
    exact (matched _ _).mp ok
  · rintro rfl
    exact ⟨_,x,StreamBuffer.series_iff.mpr ⟨(finished _ _ _).1,rfl⟩,
      Flow.Linear.runs_iff.mpr collect_eq,(matched _ _).mpr rfl⟩

theorem mismatch (schedule : Schedule) (mode : Producer) (ne : x ≠ y) :
    ¬ Checked x mode schedule y := fun checked => ne ((inspection _ _ _ _).mp (checked_iff.mp checked))

end JsProof.JSCert.Registered.StreamWatch
