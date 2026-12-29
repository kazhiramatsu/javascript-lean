import Test262BufferConversionsRead

/-!
Immutable ArrayBuffer proposal extension. The replay packet can be checked using one kernel equality per row, plus a check on the size. The source term is echoed for exact byte comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

/-- No production contains a dynamic Script, a 'with' environment or a
reference whose result depends on the choice between Script modes. This
keeps the original bytes attached to both versions via script. -/
def Pass (strict : Bool) (source : String) : Prop :=
  ∃ header p, source = script strict (header ++ render p) ∧
    headerOK header = true ∧ Runs p

theorem pass_both (p : Packet) {header : String}
    (comment : headerOK header = true) (size : sized p.program = true)
    (strict : Bool) : Pass strict (script strict (header ++ render p.program)) :=
  ⟨_,_,rfl,comment,runs (p.checked size)⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ header p, source = script strict (header ++ render p) ∧
    headerOK header = true ∧ check p = true := by
  obtain ⟨header,p,spelling,intro,all⟩ := ok
  exact ⟨header,p,spelling,intro,runs_iff.mpr all⟩

theorem pass_of_read (spelling : raw = header ++ body) (comment : headerOK header = true)
    (parsed : read body = some p) (ok : check p = true) :
    ∀ strict, Pass strict (script strict raw) := by
  rw [spelling,read_verified parsed]
  exact fun _ => ⟨_,_,rfl,comment,runs ok⟩

def accepted (body : String) := match read body with
  | none => false
  | some p => check p

theorem accepted_iff (body : String) :
    accepted body = true ↔ ∃ p, read body = some p ∧ Runs p := by
  rw [accepted]
  cases hit : read body with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨_,no,_⟩; cases no
  | some p =>
    constructor
    · exact fun ok => ⟨_,rfl,runs ok⟩
    · rintro ⟨_,eq,run⟩; cases eq; exact runs_iff.mpr run

end JsProof.Test262.BufferConversions
