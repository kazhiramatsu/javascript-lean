import Test262IteratorJoinSyntax
import Test262IteratorStreamOperands

/-!
Whole-array and borrowed receiver assertions. Inputs may contain
string literals, exact numbers, booleans, null, undefined or a named
object with a user-defined conversion. Bare symbols are constructed
fresh and only their non-object category is observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

namespace Read
open KeyedTable.Read (Reader take datum label word)
open IteratorStream.Read (list)
abbrev string := KeyedTable.Read.text

def same := take [.word "assert",.dot,.word "sameValue",.lp]
def endCheck (t : Tokens) := do take [.semi] (← label t)
def endObj (t : Tokens) := take [.rc] ((take [.comma] t).getD t)
def func := take [.word "function",.lp,.rp,.lc]
def declaration (name : String) := take [.word "var",.word name,.eq]
def raise (t : Tokens) := do
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp] t
  take [.rp,.semi] (if let ⟨.text _,_,_⟩::u := t then u else t)
def throwing (name : String) (t : Tokens) := do
  func (← take [.word "assert",.dot,.word "throws",.lp,.word name,.comma] t)
def primitive : Reader Datum := fun t => do
  let (d,t) ← datum t
  return (d,t)
def item (allowed : String) : Reader Item := fun t => do
  if let some u := take [.word allowed] t then return (.coercible,u)
  let (d,t) ← primitive t
  return (.primitive d,t)

def single (t : Tokens) : Option (Conversion × Tokens) := do
  let t ← func (← take [.lc,.word "toString",.colon] (← declaration "coercible" t))
  let t ← raise (← take [.word "if",.lp,.word "called",.rp,.lc] t)
  let t ← take [.rc,.word "called",.eq,.word "true",.semi,.word "return"] t
  let (v,t) ← string t
  let t ← endObj (← take [.semi,.rc] t)
  return (.single v,← take [.semi] t)

def fromArray (allowed : String) : Reader Action := fun t => do
  let (xs,t) ← list (item allowed) (← same t)
  let t ← take [.dot,.word "values",.lp,.rp,.dot,.word "join",.lp] t
  let (sep,t) ← if let some u := take [.rp] t then some (Item.primitive .undef,u)
    else do
      let (v,t) ← item allowed t
      some (v,← take [.rp] t)
  let (result,t) ← string (← take [.comma] t)
  return (.join (.values xs) sep (.text result),← endCheck t)

def rows (allowed : String) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (row,t) ← fromArray allowed t
    if let some rest := take [.word "assert",.lp,.word "called",.rp,.semi] t then
      guard (allowed == "coercible")
      return row :: .flag .called true :: (← rows allowed n rest)
    return row :: (← rows allowed n t)

def arrays (t : Tokens) : Option Program := do
  let (cv,t) ← if let some u := take [.word "var",.word "called",.eq,.word "false",.semi] t
    then single u else some (Conversion.absent,t)
  let allowed := match cv with
    | .single _ => "coercible"
    | _ => ""
  let rows ← rows allowed 10 t
  guard (!rows.isEmpty)
  return ⟨.arrays,cv,rows⟩

def borrowOne : Reader Action := fun t => do
  let t ← take [.word "it",.dot,.word "join",.dot,.word "call",.lp] (← throwing "TypeError" t)
  let (receiver,t) ← if let some u := take [.word "Symbol",.lp,.rp] t
    then some (Receiver.symbol,u)
    else do
      let (d,t) ← primitive t
      some (Receiver.primitive d,t)
  let t ← endCheck (← take [.rp,.semi,.rc] t)
  return (.join receiver (.primitive .undef) .typeError,t)

def borrowed : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← borrowOne t
    return a::(← borrowed n t)

def borrow (t : Tokens) : Option Program := do
  let t ← take [.lb,.rb,.dot,.word "values",.lp,.rp,.semi] (← declaration "it" t)
  let actions ← borrowed 12 t
  guard (!actions.isEmpty)
  return ⟨.borrow,.absent,actions⟩
end Read
end JsProof.Test262.IteratorJoin
