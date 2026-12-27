import Test262DynamicReuseCapabilities
import Test262DynamicReuseGraph

/-!
Each assertion must read the declared bindings in the expected positions. Module parsing consumes the namespace declaration through the common Module reader. Its binding must remain visible inside the Promise.all handler. Script tokenization uses the two harness modes, without accepting a static import.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse.Read
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name)
open DynamicSyntax.Read (arrow)
open Objects.Assign (bind_some_iff)

def literal (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str path,_⟩ :: t ← take [.word "import",.lp] ts | none
  return (path,← take [.rp] t)

def declaration (ts : Tokens) : Option (String × Text × Tokens) := do
  let (x,t) ← name (← take [.word "const"] ts)
  let (path,t) ← literal (← take [.eq] t)
  return (x,path,← take [.semi] t)

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => take [.rp,.semi] rest
  | ts => take [.rp,.semi] ts

def compare (a b : String) (ts : Tokens) : Option Tokens := do
  message (← take [.word "assert",.dot,.word "sameValue",.lp,.word a,.comma,.word b] ts)

def properties (x : String) (ts : Tokens) : Option Tokens := do
  let t ← message (← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,
    .word "constructor",.comma,.word "Promise"] ts)
  message (← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word x,.rp,.comma,.word "Promise",.dot,.word "prototype"] t)

def fresh (ts : Tokens) : Option Paths := do
  let (a,path,t) ← declaration ts
  let (b,other,t) ← declaration t
  guard (a != b)
  let t ← message (← take [.word "assert",.dot,.word "notSameValue",.lp,.word a,.comma,.word b] t)
  let [] ← properties b (← properties a t) | none
  return ⟨path,other⟩

def assertions (g : Goal) (a b : String) (ts : Tokens) : Option Tokens := do
  let t ← compare a b ts
  match g with
  | .script => pure t
  | .imported x =>
    guard (a != x && b != x)
    compare b x (← compare a x t)

def pair (g : Goal) (ts : Tokens) : Option Paths := do
  let (path,t) ← literal (← take [.word "Promise",.dot,.word "all",.lp,.lb] ts)
  let (other,t) ← literal (← take [.comma] t)
  let t ← take [.comma,.rb,.rp,.dot,.word "then",.lp,.lp,.lb] t
  let (a,t) ← name t
  let (b,t) ← name (← take [.comma] t)
  guard (a != b)
  let t ← arrow (← take [.rb,.rp] t)
  let t ← assertions g a b (← take [.lc] t)
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
    | none
  return ⟨path,other⟩

def header (path : String) (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.word "import"] ts
  let ([.request request (.namespaceObject x)],rest) ← ModuleLive.Parse.imports t | none
  guard (Realm.available x)
  guard (decide (request = {name := path}))
  return (x,rest)

theorem header_read {path ts x rest} (ok : header path ts = some (x,rest)) (root : String) :
    ∃ t, take [.word "import"] ts = some t ∧
      ModuleLive.Parse.imports t = some ((DynamicReuse.header root path x).code,rest) := by
  unfold header at ok
  obtain ⟨t,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨code,more⟩,part,ok⟩ := bind_some_iff.mp ok
  split at ok
  next request y matched =>
    obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
    cases ok
    cases of_decide_eq_true (DynamicArgument.guard_ok same)
    exact ⟨t,first,part.trans (congrArg some matched)⟩
  next => cases ok

def imported (path : String) (ts : Tokens) : Option (String × Paths) := do
  let (x,t) ← header path ts
  return (x,← pair (.imported x) t)

structure ModuleBody (text path x : String) (p : Paths) : Prop where
  statement : ∃ ts t, Runtime.Lex.Scanned false true (bytes text) ts ∧
    header path ts = some (x,t) ∧ pair (.imported x) t = some p

def moduleRead (path source : String) := Modules.tokenizeModule source >>= imported path

theorem moduleParsed {path text x p} (h : moduleRead path text = some (x,p)) :
    ModuleBody text path x p := by
  obtain ⟨ts,read,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨y,t⟩,first,h⟩ := bind_some_iff.mp h
  obtain ⟨q,body,h⟩ := bind_some_iff.mp h
  cases h
  exact ⟨ts,t,Modules.tokenized read,first,body⟩

abbrev Reader := Tokens → Option Paths

def script (r : Reader) (source : String) := Runtime.tokenize false source >>= r

structure ScriptBody (r : Reader) (strict : Bool) (text : String) (p : Paths) : Prop where
  statement : ∃ ts, Runtime.tokenize strict text = some ts ∧
    Runtime.Lex.Scanned true true (bytes text) ts ∧ r ts = some p

theorem scriptParsed {r text p} (ok : script r text = some p) (strict : Bool) :
    ScriptBody r strict text p := by
  obtain ⟨ts,tokens,body⟩ := bind_some_iff.mp ok
  have both : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact tokens
    | true => exact (Runtime.tokenize_strict text).trans tokens
  exact ⟨ts,both,Runtime.tokenize_sound both,body⟩

end JsProof.Test262.DynamicReuse.Read
