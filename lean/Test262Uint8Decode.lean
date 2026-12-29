import Test262Uint8DecodeRead
import Test262TypedArraySetup

/-!
Source-to-probe mapping in both strictness modes. The successful factory also supplies an intrinsic prototype read and the exact backing data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Decode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method Config)
open Uint8Encode (Memory Options)

def Pass (array strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs array p

theorem verified {raw header body : String} {ts p array}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved array p = true) (strict : Bool) :
    Pass array strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass array strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ approved array p = true := by
  obtain ⟨ts,p,spelling,parsed,effects⟩ := ok
  exact ⟨ts,p,spelling,parsed,approved_iff.mpr effects⟩

theorem Pass.probes (ok : Pass array strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
      p.isEmpty = false ∧ helper p = array ∧ ∀ q ∈ p, ∃ out, run q.input = some out ∧
      Called q.input out ∧ Observed q.claim out := by
  obtain ⟨ts,p,spelling,parsed,profile,nonempty,done⟩ := ok
  refine ⟨ts,p,spelling,parsed,nonempty,profile,?_⟩
  intro q mem
  obtain ⟨out,step,hit⟩ := done.each mem
  exact ⟨out,call_iff.mpr step,step,hit⟩

theorem success_bytes {id : Nat} (step : Called ⟨none,s,opts,log⟩ (.fresh xs)) :
    ∃ h, Objects.Buffers.Move.paint id 0 xs Objects.DataViews.zeros = some h ∧
      ∀ le, Points id le h 0 xs := by
  have src := step.new_array.2.source id
  rw [Target.bytes,Target.full,List.nil_append,List.append_nil] at src
  exact src

open TypedArrayInstances TypedArrayFamily

theorem fresh_layout (step : Called q (.fresh xs)) (id : Nat) :
    PrototypeRead .uint8 (address .prototype .uint8) ∧
    ((Target.full xs).record id).length = some xs.length ∧
    Objects.Buffers.inspect (.byteLength false) (some (.array xs.length none)) =
      .normal (Objects.Buffers.sizeValue xs.length) := by
  exact ⟨prototype_read _,(step.new_array.2.witness id).2,rfl⟩

end JsProof.Test262.Uint8Decode
