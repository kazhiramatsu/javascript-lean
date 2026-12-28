import TestNegativeNames
import Test262ForInGuardLex
import Test262GlobalNames

/-!
Use the full IdentifierName scanner from the negative-language front end. This prevents adjacent escape sequences from being split into a keyword and a second binding. Escapes may only spell admissible user identifiers here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open GeneratorMeta (unpack)

def bitOr := Lexeme.word "|"

def word (c : Char) (cs : List Char) : Option (Part × List Char) := do
  let (w,tail) ← Negative.Names.readName c cs
  guard (!w.escaped || Realm.scriptIdentifier w.text)
  pure (.symbol (.word w.text),tail.rest)

theorem word_ok {c cs out} (ok : word c cs = some out) :
    ∃ w tail, Negative.Names.readName c cs = some (w,tail) ∧
      (w.escaped = true → Realm.scriptIdentifier w.text = true) ∧
      out = (.symbol (.word w.text),tail.rest) := by
  obtain ⟨⟨w,rest⟩,lex,h⟩ := unpack ok
  obtain ⟨_,safe,h⟩ := unpack h
  cases h
  refine ⟨_,_,lex,?_,rfl⟩
  intro escaped
  have accepted := ScopeEval.allowed safe
  rw [escaped] at accepted
  exact accepted

def piece (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  if idStart c || c == '\\' then word c cs
  else match c,cs with
  | '|','|'::_ | '|','='::_ => none
  | '|',_ => some (.symbol bitOr,cs)
  | _,_ => ForInGuard.piece line c cs

def scanTokens : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,t) ← piece line c cs
    let rest ← scanTokens n p.after t
    pure (p.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scanTokens (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "variableGlobal" "unsupported global binding token"

end JsProof.Test262.VariableGlobal
