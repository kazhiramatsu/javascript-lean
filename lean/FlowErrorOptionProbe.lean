import FlowErrorOptionBuild
import FlowErrorPrototypeEnumerate
import FlowLinearGuard

/-!
The descriptor helper observes its reads, performs the trial write,
restores the original value, then deletes the property. Invisibility is
a universal statement over all completed enumeration traces, so it
does not depend on choosing a walk budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCauseComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCause (V Access causeKey hidden)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
open ErrorCause (Choice Task Store)
open ErrorIdentity (Ready Target)
open ErrorBrandComposition (place place_iff)
open ErrorRender (text noGetters)
open ErrorRenderComposition (normal normal_iff read read_iff put put_iff)
open GlobalVisibility (ascii)
variable {h t : Store} {i : ObjectId} {v : V} {k : Key} {s : Text}
  {kind : ErrorIdentity.Kind} {obj : Objects.Object} {q : Choice} {m : Option Text}

open ErrorCause (trial)
variable {desc : Option Objects.Descriptor}

def slot (i : ObjectId) (k : Key) (desc : Option Objects.Descriptor) : Code Store Unit :=
  .read fun w => fetch (w.node i) fun o => require (o.own k = desc) (.done ())

theorem slot_iff : Trace (slot i k desc) h () t ↔
    (∃ o, h.node i = some o ∧ o.own k = desc) ∧ h = t := by
  rw [Trace,trace_iff,slot,effect]
  cases h.node i with
  | none => exact ⟨(fun a => nomatch a),fun ⟨⟨_,a,_⟩,_⟩ => nomatch a⟩
  | some o =>
    change effect (require (o.own k = desc) (.done ())) h = some ((),t) ↔ _
    rw [← runs_iff,require_iff,Flow.Runs.done_iff]
    constructor
    · rintro ⟨a,_,b⟩; exact ⟨⟨o,rfl,a⟩,b⟩
    · rintro ⟨⟨_,eq,a⟩,b⟩; cases eq; exact ⟨a,rfl,b⟩

def check {A : Type} [DecidableEq A] (p : Code Store A) (a : A) : Code Store Unit :=
  p.bind fun got => require (got = a) (.done ())

theorem check_iff {A : Type} [DecidableEq A] {p : Code Store A} {a : A} :
    Trace (check p a) h () t ↔ Trace p h a t := by
  rw [check,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,seen,last⟩
    obtain ⟨rfl,_,rfl⟩ := (require_iff.trans (and_congr_right fun _ =>
      Flow.Runs.done_iff)).mp last
    exact seen
  · intro seen; exact ⟨_,_,seen,require_iff.mpr ⟨rfl,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def erase (i : ObjectId) (k : Key) : Code Store Unit :=
  check (normal (Flow.OrdinaryAccess.remove i k)) true

theorem erase_iff : Trace (erase i k) h () t ↔
    Objects.Deletion.Removed h i k (.normal true,t) := by
  rw [erase,check_iff,normal_iff,Trace,trace_iff,TryDeleteComposition.remove_eq,
    Objects.Deletion.remove_iff]

def probe (i : ObjectId) (s : Text) (v : V) : Code Store Unit :=
  let key := Key.string s
  (slot i key (some (hidden v))).bind fun _ =>
  (check (read noGetters i key 1) v).bind fun _ =>
  (put noGetters i key (trial v) 1).bind fun _ =>
  (check (read noGetters i key 1) (trial v)).bind fun _ =>
  (put noGetters i key v 1).bind fun _ =>
  (check (read noGetters i key 1) v).bind fun _ =>
  (erase i key).bind fun _ => slot i key none

theorem probed (done : ErrorCause.Probe noGetters h i s v t) :
    Trace (probe i s v) h () t := by
  obtain ⟨first,seen,_,_,a,b,changed,trialRead,reset,finalRead,del,clear,_⟩ := done
  exact then_iff.mpr ⟨_,slot_iff.mpr ⟨first,rfl⟩,
    then_iff.mpr ⟨_,check_iff.mpr (read_iff.mpr seen),
    then_iff.mpr ⟨a,put_iff.mpr changed,
    then_iff.mpr ⟨_,check_iff.mpr (read_iff.mpr trialRead),
    then_iff.mpr ⟨b,put_iff.mpr reset,
    then_iff.mpr ⟨_,check_iff.mpr (read_iff.mpr finalRead),
    then_iff.mpr ⟨t,erase_iff.mpr del,slot_iff.mpr ⟨clear,rfl⟩⟩⟩⟩⟩⟩⟩⟩

theorem probe_iff : Trace (probe i s v) h () t ↔ ErrorCause.Probe noGetters h i s v t := by
  refine ⟨?_,probed⟩
  intro path
  have first := path
  rw [probe] at first
  obtain ⟨_,slotRead,_⟩ := then_iff.mp first
  obtain ⟨_,node,found⟩ := (slot_iff.mp slotRead).1
  obtain ⟨_,out⟩ := ErrorCause.probe noGetters node found
  cases (unique path (probed out)).2
  exact out

theorem invisible {keys : List Text} {fuel : Nat} {u : Store}
    (path : Trace (probe i s v) h () t)
    (walk : Trace (ErrorPrototypeComposition.entries fuel (Objects.ForIn.start i)) h keys u) :
    s ∉ keys :=
  (probe_iff.mp path).2.2.1 _ _ _ (ErrorPrototypeComposition.entries_iff.mp walk)

end JsProof.Test262.ErrorCauseComposition
