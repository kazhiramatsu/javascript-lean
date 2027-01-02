import FlowKeyedReceiverStage
import FlowKeyedInsertionInvoke

/-!
A TypeError is insufficient evidence of a receiver failure. Stop at
the receiver gate before validation, lookup or invocation. The same
receiver rejection holds for every implementation of the callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertComposition
open Values Objects Flow.Linear KeyedInsert
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Reply Leaf Base)
open KeyedTableComposition (expect)
open KeyedShape (Helper)
open KeyedGate (Trace)
open KeyedProbe (discard)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {site : Site} {c : Claim}
  {xs ys : List Command} {p : KeyedInsert.Program} {use : Helper} {strict : Bool}


variable {q : KeyedInsert.Request} {a : Attempt} {cmd : Command}

def inert := methods (fun _ _ => false) (fun _ _ _ _ => none)

def reject (q : KeyedInsert.Request) : Plan Unit :=
  (KeyedInsertion.target inert q.owner q.receiver).bind fun
    | none => .done ()
    | some _ => .blocked "receiver unexpectedly admitted"

theorem reject_iff :
    Trace (reject q) s () t ↔ Rejected s q ∧ t = s := by
  rw [reject,Trace,trace_iff,Flow.Linear.sequence,KeyedInsertion.target_eq]
  cases located : Keyed.Insert.locate inert s q.owner q.receiver with
  | none =>
    have no : ¬ Keyed.HasSlot (slots s) q.owner.kind q.receiver :=
      Keyed.Insert.locate_none.mp located
    have missed : Rejected s q := ⟨no,fun _ _ => .receiver no⟩
    constructor
    · intro hit;cases hit;exact ⟨missed,rfl⟩
    · rintro ⟨_,rfl⟩;rfl
  | some pair =>
    constructor
    · intro bad;cases bad
    · rintro ⟨bad,_⟩
      have miss : Keyed.Insert.locate inert s q.owner q.receiver = none :=
        Keyed.Insert.locate_none.mpr bad.1
      exact False.elim (by rw [miss] at located;cases located)

theorem every_callback {isFn call plan}
    (valid : KeyedInsertion.Models plan (methods isFn call))
    (ran : Trace (reject q) s () t) :
    Trace (KeyedInsertion.invoke (methods isFn call) plan q) s
      (.rejected .receiver,.typeError) t := by
  obtain ⟨no,eq⟩ := reject_iff.mp ran
  subst t
  exact (KeyedInsertion.invoke_iff (r := Keyed.Insert.error s .receiver) valid).mpr
    (no.2 isFn call)

theorem incompatible_iff : incompatible s q = true ↔ Rejected s q := by
  refine ⟨rejected,fun ok => decide_eq_true ?_⟩
  exact fun found => ok.1 (Keyed.has_slot_iff.mp found)

def command : Command → Plan Unit
  | .bind x => bindLocal (some x)
  | .reject a => .read fun s =>
    (stage a).bind fun q =>
    (reject q).bind fun _ => .read fun t => .write (restore s t) (.done ())

theorem command_iff : Trace (command cmd) s () t ↔ Step s t cmd := by
  cases cmd with
  | bind x => exact bind_iff (x := some x)
  | reject a =>
    rw [command,Trace,store_trace,store_read,← store_trace]
    change Trace _ s () t ↔ _
    rw [KeyedSchedule.joined,Step]
    apply exists_congr;intro q
    apply exists_congr;intro u
    rw [stage_iff]
    apply and_congr_right;intro _
    rw [KeyedProbe.then_iff]
    constructor
    · rintro ⟨z,seen,restored⟩
      obtain ⟨blocked,rfl⟩ := reject_iff.mp seen
      rw [Trace,store_trace,store_read,store_write] at restored
      exact ⟨blocked,(Option.some.inj restored).symm⟩
    · rintro ⟨no,rfl⟩
      exact ⟨u,reject_iff.mpr ⟨no,rfl⟩,trace_iff.mpr rfl⟩

theorem run_iff : run s cmd = some t ↔ Step s t cmd := by
  refine ⟨step_sound,?_⟩
  intro ok
  cases cmd with
  | bind x =>
    have hit := (bind_iff (s := s) (t := t) (x := some x)).mpr ok
    rw [Trace,store_trace,bind_eq] at hit
    exact hit
  | reject a =>
    obtain ⟨q,u,inputs,why,rfl⟩ := ok
    have hit := stage_iff.mpr inputs
    rw [Trace,trace_iff,stage_eq] at hit
    exact repack hit (repack (x := ()) (by rw [incompatible_iff.mpr why];rfl) rfl)

end JsProof.Test262.KeyedInsertComposition
