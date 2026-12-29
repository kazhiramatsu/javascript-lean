import Test262BufferBrandTerms

/-!
The early discriminator is only a hint. Acceptance certifies the entire lexeme stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)

open JsProof.Test262.Runtime (Lexeme Tokens)

namespace Read

def method : Tokens → Option Method
  | _ :: ⟨.word "getter",_⟩ :: _ => some .getter
  | _ :: ⟨.word "fn",_⟩ :: _ :: _ :: _ :: _ :: _ :: ⟨.word "sliceToImmutable",_⟩ :: _ =>
    some .slice
  | _ :: ⟨.word "fn",_⟩ :: _ :: _ :: _ :: _ :: _ :: ⟨.word "transferToImmutable",_⟩ :: _ =>
    some .transfer
  | _ => none

def group : Tokens → Option Group
  | [] => none
  | ⟨.word "sab",_⟩ :: _ => some .shared
  | ⟨.str x,_⟩ :: ts =>
    if x = GeneratorMeta.ascii "plain object" then some .objects
    else if x = GeneratorMeta.ascii "undefined" then some .primitives
    else group ts
  | _ :: ts => group ts

end Read

def parse (ts : Tokens) : Option Program := do
  let p : Program := ⟨← Read.method ts,← Read.group ts⟩
  let [] ← Read.take false (Read.terms p) ts | none
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at ok
  obtain ⟨m,_,a⟩ := GeneratorMeta.unpack ok
  obtain ⟨g,_,b⟩ := GeneratorMeta.unpack a
  obtain ⟨t,consumed,done⟩ := GeneratorMeta.unpack b
  cases t with
  | cons => cases done
  | nil =>
    have eq : some (Program.mk m g) = some p := done
    cases eq
    have closed := Read.consumed consumed
    rw [List.map_nil,List.append_nil] at closed
    exact closed

end JsProof.Test262.BufferBrand
