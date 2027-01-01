import FlowBufferBuildObserve
import FlowLinearSample

/-!
Each test has an independent setup heap and retains the exact
final heap and callback log. Execution uses the bounded allocation
policy in both modes. The constructor plan itself accepts any policy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBuildComposition
open Values Objects Objects.Buffers Objects.Buffers.Build Flow.Linear BufferBuild
open DataViewFlow (Trace)
variable {r : Request} {h t : State} {host : Host} {v : Objects.Value} {err : Build.Error}
  {fresh : Fresh} {c : Case} {p xs ys : BufferBuild.Program}
  {strict : Bool} {receipt : Step Fresh} {results : List (Step Fresh)}


def one (host : Host) (c : Case) : Code Unit (Step Fresh) :=
  Sample.retain (receiptOf host c.request) (validate c.test)

theorem one_iff : Sample.Seen (one host c) receipt ↔ Executed host c receipt :=
  Sample.retain_iff.trans (and_congr receipt_iff validates)

def batch (host : Host) := Flow.Events.compile (one host)

theorem append : Sample.Seen (batch host (xs ++ ys)) results ↔
    ∃ a b, Sample.Seen (batch host xs) a ∧ Sample.Seen (batch host ys) b ∧ results = a ++ b :=
  Sample.append

theorem batch_iff : Sample.Seen (batch host p) results ↔ Checked host p results := by
  induction p generalizing results with
  | nil =>
    rw [batch,Sample.nil]
    exact ⟨fun eq => eq.symm ▸ Checked.nil,fun ran => by cases ran;rfl⟩
  | cons c cs ih =>
    rw [batch,Sample.cons]
    constructor
    · rintro ⟨a,tail,first,last,rfl⟩
      exact .next (one_iff.mp first) (ih.mp last)
    · intro ok
      cases ok with
      | next first last => exact ⟨_,_,one_iff.mpr first,ih.mpr last,rfl⟩

def program := batch bounded

theorem program_iff : Sample.Seen (program p) results ↔ Checked bounded p results := batch_iff

def File (p : BufferBuild.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferBuild.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mpr ran⟩

theorem check_iff : BufferBuild.check p = true ↔ File p := by
  rw [BufferBuild.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferBuild.lex strict src ts ∧ BufferBuild.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferBuild.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferBuild.lex body = .ok ts) (parsed : BufferBuild.parse ts = some p)
    (ok : BufferBuild.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferBuild.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.BufferBuildComposition
