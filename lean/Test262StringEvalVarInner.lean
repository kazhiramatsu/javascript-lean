import Test262ScopeEvalInstantiation
import Test262StringHint

/-! A complete decoded Script with a single bare var declaration.
ASI can add a semicolon only at the end of this two-token script.
The existing inner declaration decoder still checks the name. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEvalVar
open Values (Text)
open ScopeEval (Tokens)
open Objects

def terminate : Tokens → Tokens
  | [⟨.word "var",a⟩,⟨.word n,b⟩] => [⟨.word "var",a⟩,⟨.word n,b⟩,⟨.semi,b⟩]
  | xs => xs

def inner (source : Text) : Option String := do
  guard (source.all (fun n => n < 128))
  guard ((ScopeEval.Inner.code source).map Char.toNat = source)
  let ts ← Runtime.Lex.scan false (source.length+1) false (ScopeEval.Inner.code source)
  let ⟨name,none⟩ ← ScopeEval.Inner.decode (terminate ts) | none
  guard (StringHint.Parser.legal name)
  return name

def Parsed (source : Text) (name : String) :=
  source.all (fun n => n < 128) = true ∧
    (ScopeEval.Inner.code source).map Char.toNat = source ∧
    ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code source) ts ∧
      ScopeEval.Inner.Statement (terminate ts) ⟨name,none⟩ ∧
      StringHint.Parser.legal name = true

theorem parsed {source : Text} (ok : inner source = some name) : Parsed source name := by
  unfold inner at ok
  obtain ⟨_,ascii,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,units,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨ts,scan,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨n,d⟩,decl,rest⟩ := Assign.bind_some_iff.mp rest
  cases d with
  | some => cases rest
  | none =>
    obtain ⟨_,legal,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨ScopeEval.allowed ascii,ScopeEval.allowed units,ts,Runtime.Lex.scan_sound scan,
      ScopeEval.Inner.decoded decl,ScopeEval.allowed legal⟩

end JsProof.Test262.StringEvalVar
