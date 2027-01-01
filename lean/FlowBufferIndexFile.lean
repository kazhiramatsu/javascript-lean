import FlowBufferBuildFile
import Test262BufferIndex

/-!
The decimal and hook expressions use the dedicated index reader.
Only after rounding and parsing do the requests enter the same
constructor, memory policy and observation plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferIndexComposition
open Objects Buffers Buffers.Build Flow.Linear
open BufferBuildComposition (program program_iff)
variable {p : BufferIndex.Program} {strict : Bool}


def File (p : BufferIndex.Program) : Prop := ∃ results, Sample.Seen (program p) results

theorem file_iff (strict : Bool) : File p ↔ ∃ last, BufferIndex.Runs strict p last := by
  constructor
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mp ran⟩
  · rintro ⟨last,ran⟩;exact ⟨last,program_iff.mpr ran⟩

theorem check_iff : BufferIndex.check p = true ↔ File p := by
  rw [BufferIndex.check_iff]
  exact ⟨fun checked => (file_iff false).mpr (checked false),
    fun ran mode => (file_iff mode).mp ran⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith BufferIndex.lex strict src ts ∧ BufferIndex.parse ts = some p ∧ File p

theorem pass_iff {src : String} : Pass strict src ↔ BufferIndex.Pass strict src := by
  constructor
  · rintro ⟨ts,p,tokens,read,done⟩
    obtain ⟨last,ran⟩ := (file_iff strict).mp done
    exact ⟨ts,p,last,tokens,read,ran⟩
  · rintro ⟨ts,p,last,tokens,read,ran⟩
    exact ⟨ts,p,tokens,read,(file_iff strict).mpr ⟨last,ran⟩⟩

theorem pass_both {raw header body : String} {ts : Runtime.Tokens}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : BufferIndex.lex body = .ok ts) (parsed : BufferIndex.parse ts = some p)
    (ok : BufferIndex.check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith BufferIndex.lex bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.BufferIndexComposition
