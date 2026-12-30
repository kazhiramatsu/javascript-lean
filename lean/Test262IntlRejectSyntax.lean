import Test262IntlRejectLex
import Test262SymbolIdentity

/-!
Parse a complete primitive literal or a direct null argument. The
ordinary global symbols are supplied by the intrinsic model. Multiple
fresh Symbol values are excluded from one input table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReject
open Values Objects


open Intl.Options (Site)
open JsProof.Test262.Runtime (Lexeme)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Locale where
  | empty | omitted | en
  deriving Repr, Lean.ToExpr

inductive Batch where
  | nullArg
  | options (items : List Objects.Value)
  | invalid (key : Key) (items : List Objects.Value)
  deriving Repr, Lean.ToExpr

structure Program where
  site : Site
  kind : Locale
  body : Batch
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message)
open IntlConstruction.Read (service ascii)

def endpoint (ts : Tokens) : Option (Site × Tokens) := do
  let (s,t) ← service ts
  if let some rest := take [.dot,.word "supportedLocalesOf"] t then return (⟨s,true⟩,rest)
  return (⟨s,false⟩,t)

def introSite (ts : Tokens) : Option (Option Site × Tokens) := do
  if let some t := take (IntlConstruction.Read.assertion ++ [.word "typeof"]) ts then
    let (site,t) ← endpoint t
    return (some site,← message (← take [.comma,.str (ascii "function")] t))
  return (none,ts)

def call (ts : Tokens) : Option (Site × Tokens) := do
  let t := take [.word "new"] ts
  let (site,left) ← endpoint (t.getD ts)
  guard (t.isSome != site.supportedLocales)
  return (site,← take [.lp] left)

def leaf : Reader Objects.Value
  | ⟨.word "true",_⟩::t => some (.primitive (.flag true),t)
  | ⟨.word "false",_⟩::t => some (.primitive (.flag false),t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.symbol Symbols.firstFree,t)
  | ⟨.number n,_⟩::t => some (.primitive (.number (.ofNat n)),t)
  | ⟨.word "#big",_⟩::⟨.number n,false⟩::t => some (.primitive (.big n),t)
  | ⟨.str text,_⟩::t => some (.primitive (.text text),t)
  | _ => none

def array : Nat → Reader (List Objects.Value)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← leaf ts
    let ⟨.comma,_⟩::t := t | none
    let (rest,t) ← array n t
    return (x::rest,t)

def bound (name : String) (ts : Tokens) : Option (List Objects.Value × String × Tokens) := do
  let (vs,t) ← array ts.length (← take [.word "const",.word name,.eq,.lb] ts)
  guard (vs.countP (· == .symbol Symbols.firstFree) ≤ 1)
  let ⟨.word binder,_⟩::t ← take [.semi,.word "for",.lp,.word "const"] t | none
  return (vs,binder,← take [.word "of",.word name,.rp,.lc] t)

def throws (name : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma] ts
  if let some left := take [.word "function",.lp,.rp,.lc] t then return left
  let ⟨.arrow,false⟩::⟨.lc,_⟩::left ← take [.lp,.rp] t | none
  return left

def endBody : Tokens → Option Tokens
  | ⟨.rp,_⟩::⟨.semi,_⟩::⟨.rc,_⟩::t => some t
  | ⟨.rp,_⟩::⟨.rc,_⟩::t => some t
  | _ => none

def endAssert (ts : Tokens) : Option Tokens := do
  let ts := if let ⟨.comma,_⟩::⟨.str _,_⟩::t := ts then t else ts
  let t ← take [.rp] ts
  if let ⟨.semi,_⟩::t := t then return t
  guard (t.isEmpty || t.head?.any (fun t => t.lexeme == .rc))
  return t
end Read
end JsProof.Test262.IntlReject
