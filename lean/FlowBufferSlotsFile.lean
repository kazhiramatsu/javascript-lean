import FlowBufferSlotsCalls

/-!
The two profiles use identical operations in both script modes.
The actual number of detachments determines whether the helper belongs
to the script. The original effective-source and parse bindings remain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSlotsComposition
open Values Objects Objects.Buffers Flow.Linear BufferSlots
open DataViewFlow (Trace)
variable {g : Group} {gs rest : List Group} {k : Accessor} {s t : Slots}
  {q : Family} {ty strict withHelper : Bool} {p : BufferSlots.Program} {r : Record}
variable {world next : World} {raw : Objects.Value} {xs ys : List Objects.Value}


def program : BufferSlots.Program → Code Unit Record
  | .batch gs => exerciseAll gs
  | .prototype k =>
    (isolate (realm k none false) (protect (property k 2))).bind fun _ =>
      .done ⟨1,0,[]⟩
  | .calls k q ty => attempts k q ty

theorem program_iff : Trace (program p) () r () ↔ Runs strict p r := by
  cases p with
  | batch gs =>
    rw [program,BufferSlotsComposition.batch_iff]
    constructor
    · rintro ⟨_,ok,rfl⟩; exact .batch ok
    · intro ok; cases ok with | batch done => exact ⟨_,done,rfl⟩
  | prototype k =>
    rw [program,Trace,trace_iff,Flow.Linear.sequence,isolate_eq,prototype_ok]
    change some ((⟨1,0,[]⟩ : Record),()) = some (r,()) ↔ _
    constructor
    · intro run
      cases run
      exact .prototype (get_iff.mpr (Buffers.prototype k none false))
    · intro ok;cases ok;rfl
  | calls k q ty =>
    rw [program,attempts_iff]
    constructor
    · rintro ⟨ok,rfl⟩;exact .calls (extracted _ _).2.2 ok
    · intro run;cases run with | calls _ ok => exact ⟨ok,rfl⟩

theorem helper (ran : Trace (program p) () r ()) :
    p.withDetach = (r.detachments != 0) := ((program_iff (strict:=false)).mp ran).helper

theorem approved_iff :
    approved withHelper p = true ↔
      ∃ r, Trace (program p) () r () ∧ (r.detachments != 0) = withHelper := by
  rw [approved,Bool.and_eq_true,BufferSlots.check_iff,beq_iff_eq]
  constructor
  · rintro ⟨both,enabled⟩
    obtain ⟨last,done⟩ := both false
    exact ⟨last,program_iff.mpr done,done.helper.symm.trans enabled⟩
  · rintro ⟨last,done,ok⟩
    exact ⟨fun strict => ⟨last,program_iff.mp done⟩,(helper done).trans ok⟩

def Verified (withHelper strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧
    Trace (program p) () r () ∧ (r.detachments != 0) = withHelper

theorem verified_iff {src : String} :
    Verified withHelper strict src ↔ BufferSlots.Verified withHelper strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr program_iff Iff.rfl

theorem verified {raw header body : String} {ts p withHelper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved withHelper p = true) (strict : Bool) :
    Verified withHelper strict (script strict raw) := by
  obtain ⟨r,done,count⟩ := approved_iff.mp ok
  exact ⟨ts,p,r,lexedWith lex bind comment tokens strict,parsed,done,count⟩

end JsProof.Test262.BufferSlotsComposition
