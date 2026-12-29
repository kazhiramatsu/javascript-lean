import Test262ArrayBoundaryPush
import Test262ArrayBoundaryProto

/-!
Prototype extension and a refused push use the same Array exotic
index representation. Only the source form with the correct access,
assignment and comparison sequence is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBoundary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def verify : Program → Bool
  | .push p => p.verify
  | .mutation p => p.verify

def Passed : Program → Prop
  | .push p => p.Passed
  | .mutation p => p.Passed

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | push => exact Push.sound ok
  | mutation => exact Mutation.sound ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayBoundary
