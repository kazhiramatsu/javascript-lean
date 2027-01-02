import FlowBufferMetaScript

/-!
The parsed helper flag chooses the initial realm and remains tied to the
file. Strictness changes source preparation but not this protocol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMetaComposition
open Objects BufferMeta Flow.Linear
open GeneratorMeta (World V key flag Store)
open DataViewFlow (Trace)
variable {p : BufferMeta.Program} {h t : World} {i f : ObjectId} {q : Expected}
    {r : BufferMeta.Result} {strict helper : Bool}


theorem check_iff (p : BufferMeta.Program) : check p = true ↔ ∃ r, File p r := by
  rw [BufferMeta.check_iff]
  constructor
  · intro both
    obtain ⟨r,run⟩ := both false
    exact ⟨r,(file_iff false).mpr run⟩
  · rintro ⟨r,hit⟩ mode
    exact ⟨r,(file_iff mode).mp hit⟩

theorem approved_iff : approved helper p = true ↔ (∃ r, File p r) ∧ p.helper = helper := by
  rw [approved,Bool.and_eq_true,check_iff,beq_iff_eq]

def Verified (helper strict : Bool) (src : String) :=
  ∃ ts p r, LexedWith lex strict src ts ∧ parse ts = some p ∧ File p r ∧
    p.helper = helper

theorem verified_iff {src : String} :
    Verified helper strict src ↔ BufferMeta.Verified helper strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr (file_iff strict) Iff.rfl

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Verified helper strict (script strict raw) := by
  obtain ⟨⟨r,steps⟩,enabled⟩ := approved_iff.mp ok
  exact ⟨ts,p,r,lexedWith lex bind comment tokens strict,parsed,steps,enabled⟩

theorem replay {src : String} (ok : Verified helper strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,r,lexed,parsed,ran,eq⟩ := ok
  exact ⟨ts,p,lexed,parsed,approved_iff.mpr ⟨⟨r,ran⟩,eq⟩⟩

end JsProof.Test262.BufferMetaComposition
