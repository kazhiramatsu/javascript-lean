import JModelIteratorLiveExpect

/-!
Interleave requests, replacements, identity comparisons and property reads. State changes on successful property reads are retained.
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
def Step (fixed : Bool) (s : IteratorLive.State) (cmd : Command) (z : IteratorLive.State) :=
  match cmd with
  | .request q _ want => ∃ out, Perform fixed s q out ∧ Observe fixed want out ∧
      z = {s with heap := out.2}
  | .replace q b => Replace s q b z
  | .distinct flag => decide (s.receiver ≠ s.handle.id) = flag ∧ z = s
  | .read name d => ∃ t,
      Ends (IteratorProperty.load IteratorTrace.call s.receiver (key name))
        s.heap (.normal (.primitive d)) t ∧ z = {s with heap := t}

theorem step_iff : Step false s cmd z ↔ IteratorLive.Executed s cmd z := by
  constructor
  · intro path
    cases cmd with
    | request q arg want =>
      obtain ⟨out,run,seen,rfl⟩ := path
      exact .request (perform_iff.mp run) (observe_iff.mp seen)
    | replace => exact .replace (replaced.mp path)
    | distinct =>
      obtain ⟨yes,rfl⟩ := path
      exact .distinct yes
    | read =>
      obtain ⟨t,load,rfl⟩ := path
      exact .read (IteratorProperty.loaded.mp load)
  · intro run
    cases run with
    | request called seen => exact ⟨_,perform_iff.mpr called,observe_iff.mpr seen,rfl⟩
    | replace made => exact replaced.mpr made
    | distinct yes => exact ⟨yes,rfl⟩
    | read got => exact ⟨_,IteratorProperty.loaded.mpr got,rfl⟩

theorem step_checked : Step true s cmd z ↔ IteratorLive.execute s cmd = some z := by
  cases cmd with
  | request q arg want =>
    constructor
    · rintro ⟨out,run,seen,rfl⟩
      rw [IteratorLive.execute,(perform_checked _).mp run]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [observe_checked.mp seen]
      rfl
    · intro ok
      obtain ⟨out,called,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,tested,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact ⟨out,(perform_checked _).mpr called,observe_checked.mpr (guarded tested),rfl⟩
  | replace => exact replace_iff
  | distinct flag =>
    constructor
    · rintro ⟨eq,rfl⟩
      rw [IteratorLive.execute,decide_eq_true eq]
      rfl
    · intro ok
      obtain ⟨_,tested,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      exact ⟨of_decide_eq_true (guarded tested),rfl⟩
  | read name d =>
    constructor
    · rintro ⟨t,hit,rfl⟩
      rw [IteratorLive.execute,Objects.get_iff.mp (IteratorProperty.loaded.mp hit)]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [(Properties.same_iff _ _).mpr rfl]
      rfl
    · intro ok
      obtain ⟨⟨tag,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases tag with
      | normal =>
        obtain ⟨_,tested,last⟩ := Assign.bind_some_iff.mp rest
        cases last
        cases (Properties.same_iff _ _).mp (guarded tested)
        exact ⟨_,IteratorProperty.loaded.mpr (Objects.get_iff.mpr hit),rfl⟩
      | _ => cases rest

theorem project (ok : Step true s cmd z) : Step false s cmd z := by
  cases cmd with
  | request =>
    obtain ⟨out,call,seen,last⟩ := ok
    exact ⟨out,performed call,weaker seen,last⟩
  | _ => exact ok

end JsProof.JSCert.Registered.IteratorReplacement
