import Test262GlobalLayerCells
import ObjectRules

/-!
A host evalScript argument is cooked by the outer Script and then scanned as a separate complete Script. Only payloads with a successful inner parse all the way to EOF enter the evaluation rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalLayer
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lex := WhiteLex.lex

def payload : Reader Text := fun t => do
  let t ← take [.word "$262",.dot,.word "evalScript",.lp] t
  let (v,t) ← string t
  return (v,← take [.rp,.semi] t)

def inside (read : Reader α) : Reader α := fun ts => do
  let (s,t) ← payload ts
  let (value,[]) ← read (← WhiteLex.fromText s) | none
  return (value,t)

theorem entered {read : Reader α} (ok : inside read ts = some (value,tail)) :
    ∃ s tokens, payload ts = some (s,tail) ∧ s.all WhiteLex.bmp = true ∧
    WhiteLex.Scanned false (s.flatMap LiteralSpace.utf8) tokens ∧
    read tokens = some (value,[]) := by
  obtain ⟨⟨s,u⟩,raw,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨tokens,seen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,t⟩,parsed,rest⟩ := Assign.bind_some_iff.mp rest
  cases t <;> cases rest
  exact ⟨s,tokens,raw,(WhiteLex.nested seen).1,(WhiteLex.nested seen).2,parsed⟩

def declaration (nested : Bool) (read : Reader α) := if nested then inside read else read

def fixed (part : List Lexeme) : Reader Unit := fun ts => do
  pure ((),← take part ts)

def piece (nested : Bool) (part : List Lexeme) : Tokens → Option Tokens :=
  fun ts => (declaration nested (fixed part) ts).map Prod.snd

def literal (s : String) := Lexeme.str ((bytes s).map Char.toNat)

def same (part : List Lexeme) (ts : Tokens) : Option Tokens := do
  textMessage (← take ([.word "assert",.dot,.word "sameValue",.lp] ++ part) ts)

def caught (className : String) :=
  take [.word "assert",.dot,.word "throws",.lp,.word className,.comma,
    .word "function",.lp,.rp,.lc]

def closed (ts : Tokens) : Option Tokens := do
  textMessage (← take [.rc] ts)

def prevent :=
  take [.word "Object",.dot,.word "preventExtensions",.lp,.word "this",.rp,.semi]

def complete (ts : Tokens) : Option Unit :=
  match ts with
  | [] => some ()
  | _ => none

end JsProof.Test262.GlobalLayer
