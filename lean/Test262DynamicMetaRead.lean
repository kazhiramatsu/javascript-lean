import Test262DynamicMetaJobs
import Test262DynamicReuseRead

/-!
The Module reader consumes import(import.meta), the constructor-preserving promise identity check, all three negative own-property guards and both branches. Verify the catch parameter and the no-LineTerminator arrow restriction. The else branch must be present even when default host hooks make it unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name)
open DynamicActive.Intrinsic (ascii)
open Objects.Assign (bind_some_iff)

structure Program where
  promise : String
  exception : String
  deriving Repr

def initPromise (ts : Tokens) : Option (String × Tokens) := do
  let (p,t) ← name (← take [.word "const"] ts)
  let t ← take [.eq,.word "import",.lp,.word "import",.dot,.word "meta",.rp,.semi] t
  pure (p,t)

def identityCheck (p : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Promise",.dot,
    .word "resolve",.lp,.word p,.rp,.comma,.word p] ts
  DynamicReuse.Read.message t

def property (key : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take [.bang,.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "import",.dot,.word "meta",.comma] ts
  take [.rp] (← take key t)

def branch (ts : Tokens) : Option Tokens := do
  let t ← property [.str (ascii "toString")] (← take [.word "if",.lp] ts)
  let t ← property [.str (ascii "valueOf")] (← take [.both] t)
  let t ← property [.word "Symbol",.dot,.word "toPrimitive"] (← take [.both] t)
  take [.rp,.lc] t

def hook (p : String) (ts : Tokens) : Option String := do
  let (x,t) ← name (← take [.word p,.dot,.word "catch",.lp] ts)
  guard (x != p)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,
    .word "constructor",.comma,.word "TypeError"] (← DynamicSyntax.Read.arrow t)
  let t := match t with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: tail => tail
    | _ => t
  let [] ← take [.rp,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,
    .semi,.rc,.word "else",.lc,.word "$DONE",.lp,.rp,.semi,.rc] t | none
  pure x

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← initPromise ts
  let t ← identityCheck p t
  let t ← branch t
  let x ← hook p t
  pure ⟨p,x⟩

def read (src : String) := Modules.tokenizeModule src >>= parse

structure Parsed (src : String) (p : Program) : Prop where
  result : read src = some p
  tokens : ∃ ts u v w, Runtime.Lex.Scanned false true (bytes src) ts ∧
    initPromise ts = some (p.promise,u) ∧ identityCheck p.promise u = some v ∧
    branch v = some w ∧ hook p.promise w = some p.exception

theorem parsed {src p} (ok : read src = some p) : Parsed src p := by
  refine ⟨ok,?_⟩
  obtain ⟨ts,lex,ok⟩ := bind_some_iff.mp ok
  unfold parse at ok
  obtain ⟨⟨promise,u⟩,start,ok⟩ := bind_some_iff.mp ok
  obtain ⟨v,ident,ok⟩ := bind_some_iff.mp ok
  obtain ⟨w,tests,ok⟩ := bind_some_iff.mp ok
  obtain ⟨x,listen,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨ts,u,v,w,Modules.tokenized lex,start,ident,tests,listen⟩

end JsProof.Test262.DynamicMeta
