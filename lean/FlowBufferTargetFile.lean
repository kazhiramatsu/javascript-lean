import FlowBufferTargetPrepare

/-!
Both the identity of the stored prototype and the error tag are
observed on the result of construction. Empty argument lists have
a separate source index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferTargetComposition
open Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferTarget
open DataViewFlow (Trace)
open BufferBuildComposition (getterPlan getters construct)
variable {r : Request} {v : Objects.Value} {trial : Trial}
  {result : Step Fresh} {results : List (Step Fresh)} {strict : Bool}
  {p xs ys : BufferTarget.Program}


def launch (trial : Trial) (old : Objects.Value) : Code Unit (Step Fresh) :=
  (prepare trial.request old).bind fun h =>
    isolate h (construct bounded trial.request)

theorem launch_iff {old : Objects.Value} :
    Sample.Seen (launch trial old) result ↔
      Prepared trial.request ∧ Created bounded trial.request result := by
  rw [Sample.Seen,launch,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨h,⟨⟩,ready,done⟩
    obtain ⟨ok,rfl⟩ := prepared.mp (Flow.VM.execution_iff.mpr ready)
    exact ⟨ok,BufferBuildComposition.receipt_iff.mp (Flow.VM.execution_iff.mpr done)⟩
  · rintro ⟨ready,done⟩
    exact ⟨_,(),Flow.VM.execution_iff.mp (prepared.mpr ⟨ready,rfl⟩),
      Flow.VM.execution_iff.mp (BufferBuildComposition.receipt_iff.mpr done)⟩

def probe (trial : Trial) (old : Objects.Value) : Code Unit (Step Fresh) :=
  Sample.retain (launch trial old) fun out =>
    Flow.Linear.require (BufferTarget.observe trial.expected out = true) (.done ())

theorem probe_iff {old : Objects.Value} :
    Sample.Seen (probe trial old) result ↔ BufferTarget.Attempt trial result := by
  rw [probe,Sample.retain_iff,launch_iff,Sample.Seen,Flow.VM.execution_iff,
    require_iff,and_iff_left Flow.Runs.done]
  exact ⟨fun ⟨⟨ready,done⟩,ok⟩ => ⟨ready,done,ok⟩,
    fun ok => ⟨⟨ok.defined,ok.constructed⟩,ok.matched⟩⟩

def program := Flow.Events.compile (fun trial => probe trial .undef)

theorem append : Sample.Seen (program (xs ++ ys)) results ↔
    ∃ a b, Sample.Seen (program xs) a ∧ Sample.Seen (program ys) b ∧ results = a ++ b :=
  Sample.append

theorem program_iff : Sample.Seen (program p) results ↔ History p results := by
  induction p generalizing results with
  | nil =>
    rw [program,Sample.nil]
    exact ⟨fun eq => eq.symm ▸ History.nil,fun ran => by cases ran;rfl⟩
  | cons c cs ih =>
    rw [program,Sample.cons]
    constructor
    · rintro ⟨a,tail,first,last,rfl⟩
      exact .next (probe_iff.mp first) (ih.mp last)
    · intro ok
      cases ok with
      | next first last => exact ⟨_,_,probe_iff.mpr first,ih.mpr last,rfl⟩

def File (p : BufferTarget.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferTarget.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mpr ran⟩

theorem check_iff : BufferTarget.check p = true ↔ File p := by
  rw [BufferTarget.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferTarget.lex strict src ts ∧ BufferTarget.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferTarget.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferTarget.lex body = .ok ts) (parsed : BufferTarget.parse ts = some p)
    (ok : BufferTarget.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferTarget.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

def Verified (empty strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferTarget.lex strict src ts ∧ BufferTarget.parse ts = some p ∧ File p ∧
    emptyArgs p = empty

theorem verified_iff {empty : Bool} {src : String} :
    Verified empty strict src ↔ BufferTarget.Verified empty strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done,flag⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran,flag⟩
  · rintro ⟨ts,p,last,tokens,read,ran,flag⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩,flag⟩

theorem verified {raw header body : String} {ts : Runtime.Tokens} {empty : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferTarget.lex body = .ok ts) (parsed : BufferTarget.parse ts = some p)
    (ok : BufferTarget.approved empty p = true) (strict : Bool) :
    Verified empty strict (script strict raw) :=
  verified_iff.mpr (BufferTarget.verified bind comment tokens parsed ok strict)

end JsProof.Test262.BufferTargetComposition
