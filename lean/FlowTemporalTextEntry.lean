import Test262TemporalText
import FlowTemporalInvalidInvoke
import FlowTemporalFieldsBag

/-!
Resolve a shared receiver from the live internal slot. The local
ZonedDateTime case uses the row's zone and a newly allocated receiver.
No expected result participates in either operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (ready ready_iff invoke invoke_iff)

def pick {A : Type} : Option A → Code S A
  | some x => .done x
  | none => .blocked "missing successful Temporal conversion"

theorem pick_iff {A : Type} {o : Option A} {x : A} :
    Runs sys (pick o) w x t ↔ o = some x ∧ w = t := by
  cases o with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | some y =>
    constructor
    · intro run; cases run; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; exact .done

def shared (r : TemporalInvalid.Realm) (f : Family) (i : ObjectId) :
    Code S (Option ISO.Reading) :=
  seq (ready r f i) (.read fun w =>
    (pick (w.internal i)).bind fun data => .done (some ⟨data,.utc⟩))

theorem shared_iff : Runs sys (shared r f i) w b t ↔ Existing r w f i b ∧ w = t := by
  rw [shared,seq_iff]
  constructor
  · rintro ⟨_,ok,next⟩
    obtain ⟨valid,rfl⟩ := ready_iff.mp ok
    obtain ⟨data,_,read,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp next)
    obtain ⟨seen,rfl⟩ := pick_iff.mp read
    cases done
    exact ⟨⟨data,rfl,valid,seen⟩,rfl⟩
  · rintro ⟨⟨data,rfl,valid,seen⟩,rfl⟩
    exact ⟨_,ready_iff.mpr ⟨valid,rfl⟩,
      .read (Runs.bind (pick_iff.mpr ⟨seen,rfl⟩) .done)⟩

def localZone (r : TemporalInvalid.Realm) (e : TemporalText.Example) (n : Int) :
    Code S (Option ISO.Reading) :=
  (pick e.zone).bind fun name =>
  (pick (ISO.zeroZone name)).bind fun zone =>
  (TemporalFields.create r.prototype (.zonedUTC n)).bind fun j =>
    seq (invoke r ⟨.zonedDateTime,.equals⟩ j e.arg .receiver)
      (.done (some ⟨.zonedUTC n,zone⟩))

theorem local_iff {n : Int} : Runs sys (localZone r e n) w b t ↔
    Entered r w e i (.localEquals n) b t := by
  rw [localZone,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,zone,next⟩
    obtain ⟨name,rfl⟩ := pick_iff.mp zone
    obtain ⟨_,_,zero,tail⟩ := Runs.bind_iff.mp next
    obtain ⟨hit,rfl⟩ := pick_iff.mp zero
    obtain ⟨_,_,alloc,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨made,created⟩ := TemporalFields.create_iff.mp alloc
    obtain ⟨_,call,done⟩ := seq_iff.mp last
    cases done
    have inv := invoke_iff.mp call
    cases inv with
    | receiver proto op method gate =>
      exact .localEquals name hit made created (.receiver proto op method gate)
  · intro entry
    cases entry with
    | localEquals name hit made created inv =>
      exact ⟨_,_,pick_iff.mpr ⟨name,rfl⟩,
        Runs.bind (pick_iff.mpr ⟨hit,rfl⟩) (Runs.bind
          (TemporalFields.create_iff.mpr ⟨made,created⟩) (seq_iff.mpr ⟨_,invoke_iff.mpr inv,.done⟩))⟩

end JsProof.Test262.TemporalTextComposition
