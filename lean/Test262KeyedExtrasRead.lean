import Test262KeyedExtrasReadOrder

/-!
The generated callback must have zero arguments and an empty body.
The bound target is a literal-returning function and the bound receiver
is resolved from the same binding as the map. Invalid-key diagnostics
cannot run arbitrary substitutions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

namespace Read
open KeyedTable.Read (Reader take word text datum items)
open KeyedRequest.Read (name assertion)

def creation (owner : String) : Reader Creation := fun t => do
  if let some t := take [.word "new",.word "Function",.lp,.rp] t then
    return (.generated,t)
  let (d,t) ← datum (← take [.lp,.word "function",.lp,.rp,.lc,.word "return"] t)
  let t ← take [.rp,.dot,.word "bind",.lp,.word owner,.rp] (← KeyedRequest.Read.close t)
  return (.bound owner d,t)

def site : Reader Action := fun t => do
  let (owner,t) ← name (← assertion t)
  let (k,t) ← KeyedRequest.Read.leaf (← take [.dot,.word "getOrInsertComputed",.lp] t)
  let (fn,t) ← creation owner (← take [.comma] t)
  let (d,t) ← datum (← take [.rp,.comma] t)
  return (.create ⟨owner,k,fn,d⟩,← take [.rp,.semi] t)

def action : Reader Action := fun t => do
  if let some (c,t) := KeyedRequest.Read.command t then
    guard (!c.strict)
    return (.plain c,t)
  site t

def actions : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← action t
    return a::(← actions n t)

def generated : Action → Bool
  | .create ⟨_,_,.generated,_⟩ => true
  | _ => false

def forms (t : Tokens) : Option Program := do
  let code ← actions 48 t
  guard (decide ((code.filter generated).length = 1))
  return .functionCalls code

def openThrows (m : String) (t : Tokens) :=
  take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc,.word m,.dot,.word "getOrInsertComputed",.lp] t

def openLog (log : String) (t : Tokens) :=
  take [.comma,.lp,.rp,.arrow,.word log,.dot,.word "push",.lp] t

def closeLog (t : Tokens) := take [.rp,.rp,.semi,.rc,.comma] t

def invalid (t : Tokens) : Option Program := do
  let (log,t) ← name (← take [.word "var"] t)
  let (keys,t) ← name (← take [.eq,.lb,.rb,.semi,.word "var"] t)
  let (inputs,t) ← items datum .rb 32 (← take [.eq,.lb] t)
  guard (!inputs.isEmpty)
  let (m,t) ← name (← take [.semi,.word "var"] t)
  let t ← take [.eq,.word "new",.word "WeakMap",.lp,.rp,.semi,.word "for",.lp,.word "let"] t
  let (x,t) ← name t
  guard (log != keys && log != m && keys != m && x != log && x != keys && x != m)
  let t ← openThrows m (← take [.word "of",.word keys,.rp,.lc] t)
  let t ← openLog log (← take [.word x] t)
  let t ← closeLog (← take [.word ("#template/" ++ x)] t)
  let t ← openThrows m (← take [.word ("#template-type/" ++ x),.rp,.semi,.rc] t)
  let (.intern s,t) ← KeyedTable.Read.symbol t | none
  let (_,t) ← text (← openLog log t)
  let (_,t) ← text (← closeLog t)
  let [] ← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,.word log,
    .comma,.lb,.rb,.rp,.semi] t | none
  return .invalid ⟨m,inputs,s,x⟩

end Read

def parse (ts : Tokens) :=
  Read.order ts <|> Read.capture ts <|> Read.invalid ts <|> Read.forms ts
end JsProof.Test262.KeyedExtras
