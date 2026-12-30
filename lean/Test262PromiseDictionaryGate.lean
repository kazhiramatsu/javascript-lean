import Test262PromiseDictionaryGateBoundary
import Test262PromiseDictionaryGateSupplied
import Test262Reflexivity

/-!
Both proposal methods first use NewPromiseCapability and GetPromiseResolve. The only path that enters the variant-specific step calls Invoke on a primitive with no then property. The constructor and both own-property operations are modelled before the resulting rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def verify : Program → Bool
  | .sequence xs => !xs.isEmpty && xs.all Checkpoint.check
  | .invalid _ custom expected => decide ((target custom).kind = expected)
  | .constructed _ c => c.matches

def Passed : Program → Prop
  | .sequence xs => xs.isEmpty = false ∧ Stops xs
  | .invalid _ custom expected => Aborted custom expected
  | .constructed v c => Constructed c ∧ Consumed v

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | sequence xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,stops ok.2⟩
  | invalid => exact aborted ok
  | constructed v _ => exact ⟨constructed ok,consumed v⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.PromiseDictionaryGate
