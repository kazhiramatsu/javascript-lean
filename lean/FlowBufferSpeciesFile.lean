import FlowBufferSpeciesAction
import FlowLinearSample
import FlowLinearIsolate

/-!
Forget only the byte image when matching the historical script
receipt. The actual terminal image is determined by the result list.
The profile starts with zero-initialized source and destination bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSpeciesComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSpecies
open DataViewFlow (Trace)
variable {p : BufferSpecies.Program} {h t u : Slice.Store} {k : Place} {v : Objects.Value}
  {s strict : Bool} {length : Nat} {w : Window} {body : Body} {result : Slice.Result}
  {xs ys : List Action} {log : List Slice.Result}


variable {A : Type} {code : Code Memory A} {answer : A} {data : Bytes}

def projected (code : Code Memory A) (h : Store) (data : Bytes) : Code Unit (A × Store) :=
  (isolate (h,data) code).bind fun pair => .done (pair.1,pair.2.1)

theorem projected_iff :
    Sample.Seen (projected code h data) (answer,t) ↔ ∃ d, Trace code (h,data) answer (t,d) := by
  rw [Sample.Seen,projected,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨a,u,d⟩,⟨⟩,first,last⟩
    cases last
    exact ⟨d,Flow.VM.execution_iff.mpr (isolate_iff.mp first).1⟩
  · rintro ⟨d,done⟩
    exact ⟨(answer,t,d),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp done,rfl⟩,.done⟩

def program (p : BufferSpecies.Program) :=
  projected (statements p p.actions) initial DataViews.zeros

theorem program_iff {results : List Slice.Result × Store} :
    Sample.Seen (program p) results ↔ Steps p p.actions initial results := by
  obtain ⟨log,t⟩ := results
  rw [program,projected_iff]
  exact ⟨fun ⟨_,done⟩ => (sound done).1,fun done => ⟨_,complete done _⟩⟩

theorem canonical (done : Sample.Seen (program p) (log,t)) :
    Trace (statements p p.actions) (initial,DataViews.zeros) log
      (t,written p.window log DataViews.zeros) :=
  complete (program_iff.mp done) _

def File (p : BufferSpecies.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferSpecies.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mpr ran⟩

theorem check_iff : BufferSpecies.check p = true ↔ File p := by
  rw [BufferSpecies.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferSpecies.lex strict src ts ∧ BufferSpecies.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferSpecies.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferSpecies.lex body = .ok ts) (parsed : BufferSpecies.parse ts = some p)
    (ok : BufferSpecies.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferSpecies.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.BufferSpeciesComposition
