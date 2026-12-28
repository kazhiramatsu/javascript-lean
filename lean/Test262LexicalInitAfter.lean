import Test262LexicalInitEval
import Test262Reflexivity

/-!
Independent postcondition after initialization. This covers a subsequent call through the same captured address. The original scripts invoke the function exactly once before initialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open ForOf.Lexical (num)

theorem one_plus : plusOne (num 1) = some (num 2) := by kernel_rfl

theorem undefined_plus : plusOne .undef = some (.primitive (.number .nan)) := by kernel_rfl

def initialValue (fixed : Bool) : Objects.Value :=
  if fixed then num 1 else .undef

def afterwards (i : Site) (fixed : Bool) (s : Store) : Body → Outcome
  | .getter => (.ok (if fixed then num 2 else .primitive (.number .nan)),s)
  | .setter => if fixed then (.error (.immutable i),s)
    else (.ok .undef,initialized i false (num 1) s)

theorem after {i fixed s env} (hit : AsyncNamedScope.get env = some i)
    (ok : lookup i s = some ⟨fixed,.initialized (initialValue fixed)⟩)
    (strict : Bool) (body : Body) :
    Closure.call ⟨env,strict,body⟩ s = some (afterwards i fixed s body) := by
  cases fixed <;> cases body
  · exact reading hit ok undefined_plus strict
  · exact writing hit ok strict
  · exact reading hit ok one_plus strict
  · exact writing_const hit ok strict

end JsProof.Test262.LexicalInit
