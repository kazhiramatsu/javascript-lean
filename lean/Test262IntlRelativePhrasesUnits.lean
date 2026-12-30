import Test262IntlRelativePhrasesSyntax

/-!
Evaluate regular stem suffixes, constant abbreviations, object
fields and destructuring defaults from the script. Each option record
is read after determining the source of the unit table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativePhrases
open Values Objects


open Intl.Phrase
open PromiseMethod (Reader take sameLine)
namespace Read

inductive Table where
  | longEN | shortEN | regular | fixed
  deriving DecidableEq

def helper (array : Bool) : Reader Table := fun ts => do
  if let ⟨.word "function",_⟩::⟨.word name,_⟩::t := ts then
    guard (name = "regular" ∨ name = "always")
    let fixed := name = "always"
    let t ← take [.lp,.word "s",.rp,.lc,.word "return"] t
    guard (sameLine t)
    let plus (c : Nat) : Words := if fixed then [] else [.plus,.str [c]]
    let t ← take ([.lc,literal "many",.colon,.word "s",.comma,literal "few",.colon,
      .word "s"] ++ plus 121 ++ [.comma,literal "one",.colon,.word "s"] ++ plus 281) t
    let t ← if array then take ([.comma,literal "other",.colon,.word "s"] ++ plus 121) t
      else some t
    return (if fixed then .fixed else .regular,← take [.rc,.rc] (comma t))
  let t ← take [.word "const",.word "units",.eq] ts
  if let ⟨.lb,_⟩::_ := t then return (.longEN,ts)
  return (.shortEN,ts)

def label (name : String) : Reader Text := fun ts => do
  string (← take [literal name,.colon] ts)

def explicit (array : Bool) : Reader Inflected := fun ts => do
  let t ← take [.lc] ts
  let t ← match t with
    | ⟨.number 1000,_⟩::⟨.colon,_⟩::⟨.str _,_⟩::⟨.comma,_⟩::u => some u
    | _ => some t
  let (m,t) ← label "many" t
  let (f,t) ← label "few" (← take [.comma] t)
  let (o,t) ← label "one" (← take [.comma] t)
  let (other,t) ← if array then label "other" (← take [.comma] t) else some ([],t)
  return (⟨o,f,m,other⟩,← take [.rc] (comma t))

def generated (array : Bool) (mode : Table) : Reader Inflected := fun ts => do
  if let ⟨.lc,_⟩::_ := ts then return ← explicit array ts
  let name := if mode = .regular then "regular" else "always"
  let (s,t) ← string (← take [.word name,.lp] ts)
  let t ← take [.rp] t
  if mode = .fixed then return (.all s,t)
  return (⟨s++[281],s++[121],s,if array then s++[121] else []⟩,t)

def row (array : Bool) (mode : Table) : Reader Row := fun ts => do
  let (u,t) ← item ts
  if mode = .longEN then return (⟨u,.all u.word,[]⟩,t)
  let t ← take [.colon] t
  let (forms,t) ← if mode = .shortEN then short t else generated array mode t
  return (⟨u,forms,[]⟩,t)

def table (array : Bool) : Reader (Table × List Row) := fun ts => do
  let (mode,t) ← helper array ts
  let l : Runtime.Lexeme := if mode = .longEN then .lb else .lc
  let r : Runtime.Lexeme := if mode = .longEN then .rb else .rc
  let t ← take [.word "const",.word "units",.eq,l] t
  let (rows,t) ← elements r (row array mode) (t.length+1) t
  return ((mode,rows),← take [.semi] t)

def method (array : Bool) := if array then "formatToParts" else "format"

def configuration (array : Bool) (mode : Table) : Reader Layout := fun ts => do
  let en := mode = .longEN ∨ mode = .shortEN
  let t ← take [.word "const",.word "rtf",.eq,.word "new",.word "Intl",.dot,
      .word "RelativeTimeFormat",.lp,literal (if en then "en-US" else "pl-PL")] ts
  let (layout,t) ← inspect mode t
  let (_,t) ← string (← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word "rtf",.dot,.word (method array),.comma,literal "function",.comma] t)
  return (layout,← take [.rp,.semi] t)
where
  inspect (mode : Table) : Reader Layout := fun ts => do
    if let ⟨.rp,_⟩::_ := ts then
      guard (mode = .longEN)
      return (.english,ts)
    let t ← take [.comma,.lc] ts
    let (key,t) ← string t
    let (val,t) ← string (← take [.colon] t)
    let t ← take [.rc] (comma t)
    if mode = .longEN then
      guard (key = Intl.Options.ascii "numeric" ∧ val = Intl.Options.ascii "auto")
      return (.automatic,t)
    guard (key = Intl.Options.ascii "style")
    if mode = .regular then
      guard (val = Intl.Options.ascii "long")
      return (.polish,t)
    if mode = .fixed ∧ val = Intl.Options.ascii "narrow" then return (.narrow,t)
    guard (val = Intl.Options.ascii "short")
    return (if mode = .shortEN then .englishShort else .polishShort,t)

end Read
end JsProof.Test262.IntlRelativePhrases
