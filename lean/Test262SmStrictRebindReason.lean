import Test262SmStrictRebindRead

/-!
The ordinary declaration introduces a restricted name under an exact directive. In the obsolete comprehension forms a bare identifier and the same-line keyword for already violate the permitted continuation rule. A missing decoding is unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictRebind
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open TryCatch (World)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff Id)


def pair (id : Id) : Negative.RawErrors.Pair :=
  ⟨⟨id.name,false⟩,⟨"for",false⟩,false⟩

def Defect (caller : Bool) : Reason → Prop
  | .binding id => ¬ Negative.Names.Permitted (mode caller true) id.binding
  | .adjacent id => ¬ (pair id).Valid

theorem defect (caller : Bool) (r : Reason) : Defect caller r := by
  cases r with
  | binding id =>
    intro ok
    have strict : mode caller true = true := SmStrictSyntax.strict_iff.mpr (.inr rfl)
    have no := SmStrictSyntax.binding_iff.mp ok
    cases strict.symm.trans no
  | adjacent id =>
    intro ok
    have first : Negative.RawErrors.simpleHead (pair id).left = true := by cases id <;> rfl
    have last : Negative.RawErrors.infixWord (pair id).right = false := by cases id <;> rfl
    rcases ok first with line|op
    · cases line
    · cases last.symm.trans op

def bad (s : Text) := (analyze inner s).isSome

def Invalid (s : Text) :=
  ∃ reason, Decoded inner s reason ∧ (∀ caller, Defect caller reason) ∧ SmCaught.Rejected bad s

theorem bad_iff {s} : bad s = true ↔ Invalid s := by
  constructor
  · intro yes
    have rejected := SmCaught.rejected_iff.mp yes
    unfold bad at yes
    cases read : analyze inner s with
    | none => rw [read] at yes;cases yes
    | some r => exact ⟨r,decoded_iff.mp read,fun c => defect c r,rejected⟩
  · rintro ⟨r,read,_⟩
    unfold bad
    rw [decoded_iff.mpr read];rfl

theorem unsupported {s} (unknown : analyze inner s = none) (caller direct h) :
    EvalResult.perform (SmCaught.engine bad) true ⟨caller,direct⟩ (.primitive (.text s)) h =
      none := by
  have rejected : bad s = false := by unfold bad;rw [unknown];rfl
  have missing : (SmCaught.engine bad).parse s = none := by
    unfold SmCaught.engine
    dsimp only
    rw [rejected];rfl
  cases hit : EvalResult.perform (SmCaught.engine bad) true ⟨caller,direct⟩
      (.primitive (.text s)) h with
  | none => rfl
  | some r =>
    obtain ⟨c,t⟩ := r
    cases EvalResult.perform_iff.mp hit with
    | identity eq => cases eq
    | invalid value _ result | empty value _ result =>
      cases value
      rw [missing] at result
      cases result
    | complete _ _ _ run => cases run

end JsProof.Test262.SmStrictRebind
