import Test262NumeralLex
import JModelReadProgram

/-!
A finite stream derivation supplies its own scanner budget. This works
for any token reader, without assuming a byte bound for escaped literals.
The witness connects relational tokenizations to executable file plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.ScannedFile
open Test262 Test262.Numeral.Scanner

abbrev Reader := Bool → Char → Runtime.Input → Option (Runtime.Lex.Part × Runtime.Input)

variable {reader : Reader} {cs : Runtime.Input} {ts : Runtime.Tokens} {line strict : Bool}
  {src : String} {P W A : Type} {parser : Runtime.Tokens → Option P}
  {code : P → Flow.Linear.Code W A} {s : W} {post : P → A → W → Prop}

theorem scanned : Stream.Scanned reader line cs ts ↔
    ∃ fuel, Stream.scan reader fuel line cs = some ts := by
  constructor
  · intro run
    induction run with
    | done => exact ⟨1,rfl⟩
    | step first _ ih =>
      obtain ⟨fuel,tail⟩ := ih
      refine ⟨fuel+1,?_⟩
      rw [Stream.scan,first]
      simp only [Option.bind_eq_bind,Option.bind_some,tail]
      rfl
  · rintro ⟨_,read⟩; exact Stream.sound read

def lexer (reader : Reader) (fuel : Nat) (body : String) : JsProof.Result Runtime.Tokens :=
  match Stream.scan reader fuel false (bytes body) with
  | some tokens => .ok tokens
  | none => reject "syntax" "token stream did not complete"

theorem lex_iff {n : Nat} {body : String} :
    lexer reader n body = .ok ts ↔ Stream.scan reader n false (bytes body) = some ts := by
  rw [lexer]
  cases Stream.scan reader n false (bytes body) with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some t =>
    constructor <;> intro h <;> cases h <;> rfl

def Source (reader : Reader) (parser : Runtime.Tokens → Option P)
    (code : P → Flow.Linear.Code W A) (s : W) (post : P → A → W → Prop)
    (strict : Bool) (src : String) :=
  ∃ fuel, ReadProgram.File (lexer reader fuel) parser code s post strict src

theorem file_iff :
    Source reader parser code s post strict src ↔
    ∃ head input tokens p, src = script strict (head ++ input) ∧ headerOK head = true ∧
      Stream.Scanned reader false (bytes input) tokens ∧ parser tokens = some p ∧
      ∃ v t, ReadProgram.Trace (code p) s v t ∧ post p v t := by
  constructor
  · rintro ⟨n,file⟩
    obtain ⟨tokens,p,⟨head,input,eq,comment,read⟩,parsed,ok⟩ := ReadProgram.file_iff.mp file
    exact ⟨head,input,tokens,p,eq,comment,scanned.mpr ⟨n,lex_iff.mp read⟩,parsed,ok⟩
  · rintro ⟨head,input,tokens,p,eq,comment,read,parsed,ok⟩
    obtain ⟨n,done⟩ := scanned.mp read
    exact ⟨n,ReadProgram.file_iff.mpr
      ⟨tokens,p,⟨head,input,eq,comment,lex_iff.mpr done⟩,parsed,ok⟩⟩

end JsProof.JSCert.Registered.ScannedFile
