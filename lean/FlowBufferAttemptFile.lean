import FlowBufferAttemptReport

/-!
The detach helper remains indexed by the source. The two resize
cases have distinct argument heaps. The first hook detaches its
buffer, while the second starts with an already detached one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferAttemptComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear BufferAttempt
open DataViewFlow (Trace)
variable {op : Operation} {a : Argument} {b : Slots} {c : Case} {result : Report}
  {xs ys : List Case} {p : BufferAttempt.Program} {results : List Report} {strict : Bool}


theorem reentry : Sample.Seen (program ⟨.resize,.reenter⟩) BufferAttempt.reentered :=
  (program_iff false).mpr (BufferAttempt.reentry false)

theorem only_reentry (seen : Sample.Seen (program ⟨.resize,.reenter⟩) results) :
    results = BufferAttempt.reentered := reentry_only ((program_iff false).mp seen)

theorem hostile (seen : Sample.Seen (program ⟨op,.hostile⟩) results) :
    results = [⟨.conversion,some (block op.shared 0 (if op.needsLimit then some 4 else none)),
      [.valueOf,.toString]⟩] :=
  hostile_order ((program_iff false).mp seen)

def File (p : BufferAttempt.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferAttempt.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mpr ran⟩

theorem check_iff : BufferAttempt.check p = true ↔ File p := by
  rw [BufferAttempt.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferAttempt.lex strict src ts ∧ BufferAttempt.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferAttempt.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferAttempt.lex body = .ok ts) (parsed : BufferAttempt.parse ts = some p)
    (ok : BufferAttempt.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferAttempt.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

def Verified (withHelper strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferAttempt.lex strict src ts ∧ BufferAttempt.parse ts = some p ∧ File p ∧
    (p.detachments != 0) = withHelper

theorem verified_iff {withHelper : Bool} {src : String} :
    Verified withHelper strict src ↔ BufferAttempt.Verified withHelper strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done,flag⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran,flag⟩
  · rintro ⟨ts,p,last,tokens,read,ran,flag⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩,flag⟩

theorem verified {raw header body : String} {ts : Runtime.Tokens} {withHelper : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferAttempt.lex body = .ok ts) (parsed : BufferAttempt.parse ts = some p)
    (ok : BufferAttempt.approved withHelper p = true) (strict : Bool) :
    Verified withHelper strict (script strict raw) :=
  verified_iff.mpr (BufferAttempt.verified bind comment tokens parsed ok strict)

end JsProof.Test262.BufferAttemptComposition
