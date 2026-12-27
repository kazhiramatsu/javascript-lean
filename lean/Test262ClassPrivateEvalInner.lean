import Test262ClassPrivateEvalSyntax

/-!
Read one eval argument twice. The first reader decodes the outer
string literal. This reader lexes the resulting ASCII Script and
requires a complete parse, including the assignment when present.
The receiver of a member expression in the Script is read separately
from the lexical private identifier.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

namespace Read

abbrev take := Fresh.Read.take
abbrev noLine := Fresh.Read.noLine
abbrev param := Fresh.Read.param

def key (ts : Tokens) : Option (String × Tokens) := do
  let (name,rest) ← Fresh.Read.publicName ts
  guard (Realm.available name)
  return (name,rest)

def cls (ts : Tokens) : Option (String × Tokens) := do
  let (name,rest) ← word ts
  guard (className name)
  return (name,rest)

def tokens (text : Text) : Option Tokens := do
  guard (text.all fun unit => unit < 128)
  let .ok ts := lexAll (String.ofList (text.map Char.ofNat)) | none
  return ts

def base (ts : Tokens) : Option (Base × Tokens) := do
  if let some rest := eat (.word "this") ts then return (.receiver,rest)
  if let some rest := eat (.word "new") ts then
    let (c,rest) ← cls rest
    return (.construct c,← take [.lp,.rp] rest)
  let (x,rest) ← param ts
  return (.local x,rest)

def assignment (marker : Option String) (ts : Tokens) : Option Tokens :=
  match marker with
  | none => some ts
  | some name => take [.word name,.assign,.word "true",.semi] ts

def target (ts : Tokens) : Option (Base × String × Tokens) := do
  let (obj,rest) ← base ts
  let ⟨.hidden label,_⟩::tail ← eat .dot rest | none
  guard (label != "constructor")
  return (obj,label,tail)

def inner (marker : Option String) (params : List String) (text : Text) :
    Option Code := do
  let ts ← tokens text
  let rest ← assignment marker ts
  let (base,label,tail) ← target rest
  let (op,remaining) ← Fresh.Read.operation params tail
  let [] ← terminate remaining | none
  return ⟨text,marker,base,label,op⟩

theorem complete {marker params text code} (ok : inner marker params text = some code) :
    code.text = text ∧ code.marker = marker ∧
      ∃ ts rest tail remaining, tokens text = some ts ∧ assignment marker ts = some rest ∧
        target rest = some (code.target,code.label,tail) ∧
        Fresh.Read.operation params tail = some (code.op,remaining) ∧
        terminate remaining = some [] := by
  rw [inner] at ok
  obtain ⟨ts,lexed,ok⟩ := splitBind ok
  obtain ⟨rest,written,ok⟩ := splitBind ok
  obtain ⟨⟨base,label,tail⟩,access,ok⟩ := splitBind ok
  obtain ⟨⟨op,remaining⟩,read,ok⟩ := splitBind ok
  obtain ⟨left,finished,ok⟩ := splitBind ok
  cases left with
  | cons => cases ok
  | nil =>
    cases ok
    exact ⟨rfl,rfl,ts,rest,tail,remaining,lexed,written,access,read,finished⟩

def direct (marker : Option String) (params : List String) (ts : Tokens) :
    Option (Code × Tokens) := do
  let ⟨.text text,_⟩::⟨.rp,_⟩::tail ← take [.word "eval",.lp] ts | none
  let code ← inner marker params text
  return (code,tail)

def access (params : List String) (ts : Tokens) : Option (Code × Tokens) := do
  let (code,rest) ← direct none params ts
  guard (code.target == .receiver)
  if let .invoke (some _) := code.op then return ← none
  return (code,rest)

def probe (marker : String) (ts : Tokens) : Option (Code × Tokens) := do
  let (code,rest) ← direct (some marker) [] ts
  guard (code.op == .read)
  return (code,← terminate rest)

def finishComparison (ts : Tokens) : Option (Datum × Tokens) := do
  let (d,rest) ← literal (← eat .comma ts)
  return (d,← Fresh.Read.finish rest)

def compareStart := take [.word "assert",.dot,.word "sameValue",.lp]

def throws (error : String) := take [.word "assert",.dot,.word "throws",.lp,
  .word error,.comma,.word "function",.lp,.rp,.lc]

def throwEnd (ts : Tokens) := do Fresh.Read.finish (← eat .rc ts)

end Read
end JsProof.Test262.Classes.PrivateEval
