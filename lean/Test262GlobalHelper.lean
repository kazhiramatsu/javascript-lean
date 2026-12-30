import Test262GlobalHelperProbe

/-!
Require a complete direct Script or three exact declarations in fresh nested Scripts with descriptor creation and preventExtensions between the first two. Expected flags come from the assertion object, independent of the values used to create the prior properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalHelper
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V Reader piece literal same prevent)
open JsProof.Objects.Properties (Applied Fields define_iff)
open DescriptorScripts (Store normalObject verifyPresent)

abbrev lex := WhiteLex.lex

def declaration (k : Category) (p : Position) : List Lexeme :=
  match k with
  | .function => [.word "function",.word p.name,.lp,.rp,.lc,.rc]
  | .variable => [.word "var",.word p.name,.semi]

def assertion (k : Category) (p : Position) (ts : Tokens) :=
  match k with
  | .variable => some ts
  | .function => same [.word "typeof",.word p.name,.comma,literal "function"] ts

def bit (name : String) : Reader Bool := fun ts => do
  let t ← take [.word name,.colon] ts
  ((take [.word "true"] t).map (true,·)) <|> ((take [.word "false"] t).map (false,·))

def data : Reader (Option Data) := fun ts => do
  if let some t := take [.word "value",.colon,.word "undefined",.comma] ts then
    return (some .undef,t)
  if let some t := take [.word "value",.colon,.number 0,.comma] ts then
    return (some .zero,t)
  return (none,ts)

def verify (k : Category) (p : Position) : Reader Claim := fun ts => do
  let t ← assertion k p ts
  let t ← take [.word "verifyProperty",.lp,.word "this",.comma,literal p.name,.comma,.lc] t
  let (d,t) ← data t
  let (w,t) ← bit "writable" t
  let (e,t) ← bit "enumerable" (← take [.comma] t)
  let (c,t) ← bit "configurable" (← take [.comma] t)
  let t := (take [.comma] t).getD t
  return (⟨d,w,e,c⟩,← take [.rc,.rp,.semi] t)

def inlineDecl (k : Category) (ts : Tokens) : Option Program := do
  let (d,t) ← verify k .fresh ts
  let [] ← take (declaration k .fresh) t | none
  return ⟨k,d,none⟩

def fieldsOf (k : Category) (cfg : Bool) :=
  let slot := if cfg then Position.configurable else Position.permanent
  let flag := if k = .function then "true" else "false"
  let flags : List Lexeme :=
    if k = .function && cfg then []
    else [.word "writable",.colon,.word flag,.comma,.word "enumerable",.colon,.word flag,.comma]
  take ([.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,
    literal slot.name,.comma,.lc,.word "configurable",.colon,.word (if cfg then "true" else "false"),
    .comma] ++ flags ++ [.word "value",.colon,.number 0,.rc,.rp,.semi])

def nested (k : Category) (p : Position) : Reader Claim := fun ts => do
  verify k p (← piece true (declaration k p) ts)

def grouped (k : Category) (ts : Tokens) : Option Program := do
  let (d,t) ← nested k .fresh ts
  let t ← prevent (← fieldsOf k false (← fieldsOf k true t))
  let (a,t) ← nested k .configurable t
  let (b,[]) ← nested k .permanent t | none
  return ⟨k,d,some (a,b)⟩

def parse (ts : Tokens) : Option Program :=
  inlineDecl .function ts <|> inlineDecl .variable ts <|>
    grouped .function ts <|> grouped .variable ts

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.GlobalHelper
