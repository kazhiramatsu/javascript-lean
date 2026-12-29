import Test262GeneratorFormalRead
import Test262Reflexivity

/-!
In the entire declaration family the yielded value is exactly
the number supplied as argument, for any represented input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorFormal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
private theorem declaration_check :
    (fun n => check ⟨.declaration,n,none,none,n,none⟩) = (fun n => do
      guard (decide ((some (num n) : Option V) = some (num n)))
      pure true) := by kernel_rfl

theorem awaited (n : Nat) :
    verify ⟨.declaration,n,none,none,n,none⟩ = true := by
  rw [verify,decide_eq_true_eq,congrFun declaration_check n,decide_eq_true rfl];rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.GeneratorFormal
