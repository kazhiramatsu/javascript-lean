import Test262DynamicIndirectLink
import Test262DynamicIndirectReport

/-!
Check the Script and the module declaring the default import separately. Each promise assertion reads the first namespace's default export, and the final observation reads the second namespace obtained from await. Line-sensitive async and arrow grammar is checked before entering the handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open Objects.Assign (bind_some_iff)
open ModuleAsync.Read (take sameLine name)
open DynamicReuse.Read (message literal)

def comparison (left right : List Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← take left t
  message (← take right (← take [.comma] t))

def identityChecks (expr : List Lexeme) (t : Tokens) : Option Tokens := do
  let t ← comparison ([.word "Promise",.dot,.word "resolve",.lp] ++ expr ++ [.rp]) expr t
  comparison ([.word "Object",.dot,.word "getPrototypeOf",.lp] ++ expr ++ [.rp])
    [.word "Promise",.dot,.word "prototype"] t

def identities (x : String) (ts : Tokens) : Option Tokens := do
  let term := [Lexeme.word x,.dot,.word "default"]
  comparison (term ++ [.dot,.word "constructor"]) [.word "Promise"] (← identityChecks term ts)

def finalCheck (x key : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word x,.dot,.word key,.comma] ts
  let (d,t) ← ModuleLive.Parse.literal t
  return (d,← message t)

def callback (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.dot,.word "then",.lp,.word "async"] ts
  guard (sameLine t)
  let (x,t) ← name t
  let t ← DynamicSyntax.Read.arrow t
  return (x,← take [.lc] t)

def binding (x : String) (ts : Tokens) : Option (String × Tokens) := do
  let (y,t) ← name (← take [.word "var"] ts)
  guard (x != y)
  return (y,← take [.eq,.word "await",.word x,.dot,.word "default",.semi] t)

def endThen (ts : Tokens) :=
  take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts

structure Program where
  path : Text
  expected : Datum
  deriving Repr

def parse (ts : Tokens) : Option Program := do
  let (path,t) ← literal ts
  let (x,t) ← callback t
  let t ← identities x t
  let (y,t) ← binding x t
  let (d,t) ← finalCheck y "default" t
  let [] ← endThen t | none
  return ⟨path,d⟩

def script (strict : Bool) (source : String) := Runtime.tokenize strict source >>= parse

structure Parsed (strict : Bool) (source : String) (p : Program) : Prop where
  reads : script strict source = some p
  clauses : ∃ ts u v w z q x y, Runtime.Lex.Scanned true true (bytes source) ts ∧
    literal ts = some (p.path,u) ∧ callback u = some (x,v) ∧ identities x v = some w ∧
    binding x w = some (y,z) ∧ finalCheck y "default" z = some (p.expected,q) ∧
    endThen q = some []

theorem both {text p} (ok : script false text = some p) (strict : Bool) : Parsed strict text p := by
  obtain ⟨ts,raw,steps⟩ := bind_some_iff.mp ok
  have source : Runtime.tokenize strict text = some ts := by
    cases strict with
    | false => exact raw
    | true => exact (Runtime.tokenize_strict text).trans raw
  refine ⟨bind_some_iff.mpr ⟨_,source,steps⟩,?_⟩
  unfold parse at steps
  obtain ⟨⟨path,u⟩,call,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨x,v⟩,body,steps⟩ := bind_some_iff.mp steps
  obtain ⟨w,checks,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨y,z⟩,bindingOk,steps⟩ := bind_some_iff.mp steps
  obtain ⟨⟨d,q⟩,value,steps⟩ := bind_some_iff.mp steps
  obtain ⟨tail,ending,steps⟩ := bind_some_iff.mp steps
  cases tail with
  | cons => cases steps
  | nil =>
    cases steps
    exact ⟨ts,u,v,w,z,q,x,y,Runtime.tokenize_sound source,call,body,checks,bindingOk,value,ending⟩

def expression (ts : Tokens) : Option Text := do
  let t ← take [.word "export",.word "default"] ts
  let (path,t) ← literal t
  let [] ← take [.semi] t | none
  return path

def body (text : String) := Modules.tokenizeModule text >>= expression

theorem body_read {text path} (ok : body text = some path) :
    ∃ ts u v, Runtime.Lex.Scanned false true (bytes text) ts ∧
      take [.word "export",.word "default"] ts = some u ∧
      literal u = some (path,v) ∧ take [.semi] v = some [] := by
  obtain ⟨ts,raw,h⟩ := bind_some_iff.mp ok
  unfold expression at h
  obtain ⟨u,header,h⟩ := bind_some_iff.mp h
  obtain ⟨⟨p,v⟩,request,h⟩ := bind_some_iff.mp h
  obtain ⟨tail,ending,h⟩ := bind_some_iff.mp h
  cases tail with
  | cons => cases h
  | nil =>
    cases h
    exact ⟨ts,u,v,Modules.tokenized raw,header,request,ending⟩

end JsProof.Test262.DynamicIndirect
