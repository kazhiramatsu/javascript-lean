import Test262BufferMetaRun
import Test262RuntimeLex
import Test262Source

/-!
Close every argument list, require exact receiver references, and preserve all expected descriptor flags.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferMeta
open JsProof.Values JsProof.Objects
open JsProof.Test262.GeneratorMeta (ascii)

open JsProof.Test262.Runtime (Lexeme Tokens)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Runtime.Lex.scan false (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "buffer-meta" "unsupported token"

theorem scanned {body ts} (h : lex body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  unfold lex at h
  dsimp only at h
  cases scan : Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => rw [scan] at h; cases h
  | some us => rw [scan] at h; cases h; exact Runtime.Lex.scan_sound scan

namespace Read

def take : List Lexeme → Tokens → Option Tokens
  | [], ts => some ts
  | e :: es, t :: ts => if t.lexeme = e then take es ts else none
  | _ :: _, [] => none

def speciesLookup (ts : Tokens) :=
  take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "ArrayBuffer",
    .comma,.word "Symbol",.dot,.word "species",.rp] ts

def borrow (ts : Tokens) : Option Program := do
  let r ← take [.word "var",.word "thisVal",.eq,.lc,.rc,.semi,
    .word "var",.word "accessor",.eq] ts
  let [] ← take [.dot,.word "get",.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "accessor",.dot,.word "call",.lp,.word "thisVal",.rp,.comma,
    .word "thisVal",.rp,.semi] (← speciesLookup r) | none
  return .borrow

def boolean (field : String) (ts : Tokens) : Option (Bool × Tokens) := do
  match ← take [.word field,.colon] ts with
  | ⟨.word "true",_⟩ :: r => return (true,r)
  | ⟨.word "false",_⟩ :: r => return (false,r)
  | _ => none

def helper (target : List Lexeme) (value : Bool) (ts : Tokens) : Option Expected := do
  let r ← take ([.word "verifyProperty",.lp] ++ target ++
    [.comma,.str (ascii "name"),.comma,.lc]) ts
  let (expected,r) ← if value then do
    let ⟨.str x,_⟩ :: ⟨.comma,_⟩ :: t ← take [.word "value",.colon] r | none
    pure (some x,t)
  else pure (none,r)
  let (w,r) ← boolean "writable" r
  let (e,r) ← boolean "enumerable" (← take [.comma] r)
  let (c,r) ← boolean "configurable" (← take [.comma] r)
  let [] ← take [.rc,.rp,.semi] ((take [.comma] r).getD r) | none
  return ⟨expected,w,e,c⟩

def getterName (ts : Tokens) : Option Program := do
  let r ← speciesLookup (← take [.word "var",.word "descriptor",.eq] ts)
  return .getterName (← helper [.word "descriptor",.dot,.word "get"] true (← take [.semi] r))

def ctorName (ts : Tokens) : Option Program := do
  let ⟨.str target,_⟩ :: r ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "ArrayBuffer",.dot,.word "name",.comma] ts | none
  return .ctorName target (← helper [.word "ArrayBuffer"] false (← take [.rp,.semi] r))

end Read

def parse (ts : Tokens) : Option Program :=
  Read.borrow ts <|> Read.getterName ts <|> Read.ctorName ts

end JsProof.Test262.BufferMeta
