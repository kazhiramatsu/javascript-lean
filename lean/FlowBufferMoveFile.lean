import FlowBufferMoveObserve
import FlowLinearSample

/-!
Transfer or transferToFixedLength starts from a zeroed store.
The byte-level theorem keeps the resulting memory. The script-level
projection only hides the final byte store and retains all slot results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMoveComposition
open Values Objects Objects.Buffers Objects.Buffers.Move Flow.Linear BufferMove
open DataViews (Bytes zeros)
open DataViewFlow (Trace)
variable {p : BufferMove.Program} {strict : Bool} {x : HeapImage}
  {b : Slots} {op : Method} {len : Option Nat} {result : Move.Result} {bytes after : Bytes}


def execute (p : BufferMove.Program) : Code Bytes Move.Result :=
  (form p).bind fun x => (verify p x).bind fun _ => .done x.result

theorem execute_iff :
    Trace (execute p) zeros result after ↔
      ∃ x, Formed p x ∧ Checked p x ∧ x.result = result ∧ after = x.after := by
  rw [Trace,Flow.VM.execution_iff,execute,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨y,m,build,last⟩
    obtain ⟨created,rfl⟩ := formed.mp (Flow.VM.execution_iff.mpr build)
    obtain ⟨⟨⟩,t,read,done⟩ := Flow.Runs.bind_iff.mp last
    cases done
    obtain ⟨checked,rfl⟩ := verify_iff.mp (Flow.VM.execution_iff.mpr read)
    exact ⟨y,created,checked,rfl,rfl⟩
  · rintro ⟨y,created,checked,rfl,rfl⟩
    exact ⟨y,y.after,Flow.VM.execution_iff.mp (formed.mpr ⟨created,rfl⟩),
      Flow.Runs.bind_iff.mpr ⟨(),y.after,Flow.VM.execution_iff.mp (verify_iff.mpr ⟨checked,rfl⟩),.done⟩⟩

def program (p : BufferMove.Program) : Code Unit Move.Result :=
  (isolate zeros (execute p)).bind fun image => .done image.1

theorem program_iff (mode : Bool) :
    Sample.Seen (program p) result ↔ BufferMove.Runs mode p result := by
  rw [Sample.Seen,program,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,t⟩,⟨⟩,ran,last⟩
    cases last
    obtain ⟨y,a,b,c,_⟩ := execute_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp ran).1)
    exact ⟨y,a,b,c⟩
  · rintro ⟨y,a,b,rfl⟩
    exact ⟨(y.result,y.after),(),isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (execute_iff.mpr ⟨y,a,b,rfl,rfl⟩),rfl⟩,.done⟩

def File (p : BufferMove.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferMove.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,(program_iff strict).mpr ran⟩

theorem check_iff : BufferMove.check p = true ↔ File p := by
  rw [BufferMove.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferMove.lex strict src ts ∧ BufferMove.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferMove.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferMove.lex body = .ok ts) (parsed : BufferMove.parse ts = some p)
    (ok : BufferMove.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferMove.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem observations {s : Bool} {body : String} (ok : Pass s body) :
    ∃ ts p, LexedWith BufferMove.lex s body ts ∧ BufferMove.parse ts = some p ∧
      (∀ i v, entry p.contents i = some v → v < 256 → i < p.length.getD p.size →
        entry p.expected i = some (.number (.ofNat v))) ∧
      (∀ i, p.size ≤ i → i < p.length.getD p.size →
        entry p.expected i = some (.number (.ofNat 0))) :=
  (pass_iff.mp ok).observations

end JsProof.Test262.BufferMoveComposition
