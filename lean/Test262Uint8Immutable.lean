import Test262Uint8ImmutableRead

/-!
Both Script modes, under the immutable ArrayBuffer proposal and the explicit immutable-only helper selector.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Immutable
open JsProof.Values JsProof.Objects
open TypedArrays.Immutable (World)
open ByteConversions (Column)
open TypedImmutableGate (Prepared Built full slots column usable Converted)
open Uint8Guard (Method)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.unchanged (ok : Pass strict source) (le : Bool) :
    ∃ ts p xs w, LexedWith lex strict source ts ∧ parse ts = some p ∧ Ran p le xs w := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  obtain ⟨xs,w,both⟩ := checked.endian le
  exact ⟨ts,p,xs,w,spelling,read,both⟩

end JsProof.Test262.Uint8Immutable
