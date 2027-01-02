import JModelIteratorLiveCommand
import JModelIteratorSchedule

/-!
The strict schedule witnesses each state in the checker fold and conservatively replays the ordinary descriptor observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
theorem steps : IteratorLive.Steps s commands z ↔ Series.Path (Step false) s commands z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons first rest => exact ⟨_,step_iff.mpr first,rest⟩
    · exact fun ⟨_,first,rest⟩ => .cons (step_iff.mp first) rest

theorem run_iff : Series.Path (Step true) s commands z ↔ IteratorLive.run s commands = some z :=
  IteratorSchedule.fold (step := IteratorLive.execute) (run := IteratorLive.run)
    step_checked (fun _ => rfl) (fun _ _ _ => rfl)

def Plan (fixed : Bool) (p : IteratorLive.Program) := ∃ st s z,
  Start p.definition st ∧ Capture fixed st s ∧ Series.Path (Step fixed) s p.commands z

theorem original_iff : IteratorLive.Verified p ↔ Plan false p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr start_iff.symm (and_congr capture_iff.symm steps)

theorem check_iff : Plan true p ↔ IteratorLive.check p = true := by
  constructor
  · rintro ⟨st,s,z,made,cap,run⟩
    have done : IteratorLive.evaluate p = some z :=
      Assign.bind_some_iff.mpr ⟨st,start_iff.mp made,Assign.bind_some_iff.mpr
        ⟨s,(capture_checked p.self).mp cap,run_iff.mp run⟩⟩
    rw [IteratorLive.check,done]
    rfl
  · intro ok
    cases got : IteratorLive.evaluate p with
    | none => rw [IteratorLive.check,got] at ok; cases ok
    | some z =>
      obtain ⟨st,made,rest⟩ := Assign.bind_some_iff.mp got
      obtain ⟨s,cap,run⟩ := Assign.bind_some_iff.mp rest
      exact ⟨st,s,z,start_iff.mpr made,(capture_checked p.self).mpr cap,run_iff.mpr run⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  obtain ⟨st,s,z,made,⟨cap,rest⟩,run⟩ := ok
  exact ⟨st,s,z,made,⟨IteratorAdapters.project cap,rest⟩,IteratorSchedule.project project run⟩

theorem absent_slot : ∃ (w : Wanted) (result : Response),
    Observe false w result ∧ ¬ Observe true w result :=
  ⟨.fields ⟨true,.undef⟩,(.normal (.object 0),IteratorObserved.Missing.box),
    IteratorObserved.Missing.ordinary,IteratorObserved.Missing.missing⟩

end JsProof.JSCert.Registered.IteratorReplacement
