import Test262ArrowShapeScript
import Test262ArrowBindingsRead

/-!
The scanner preserves restricted line breaks before every arrow and after
return. Anonymous declarations in a concise body are parsed as function
expressions. A predicate, an equality and an expected exception use distinct
harness forms. The reader never discards a trailing callback or assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

abbrev lex := AsyncFromSync.lexAll

namespace Read
open ArrowBindings.Read (many assertion)
open AsyncFromSync (booleanToken)

def arrow : Tokens → Option Tokens
  | ⟨.arrow,false⟩::ts => some ts
  | _ => none

theorem arrow_iff {ts tail} : arrow ts = some tail ↔ ts = ⟨.arrow,false⟩::tail := by
  constructor
  · intro ok
    cases ts with
    | nil => cases ok
    | cons token rest =>
      obtain ⟨kind,line⟩ := token
      cases kind <;> cases line <;> cases ok
      rfl
  · rintro rfl; rfl

def empty (ts : Tokens) : Option Tokens := do
  take [.lc,.rc] (← arrow (← take [.lp,.rp] ts))

def grouped (ts : Tokens) : Option Tokens := do
  take [.rp] (← empty (← take [.lp] ts))

def lookahead (ts : Tokens) : Option (Program × Tokens) := do
  let t ← arrow (← take [.word "x"] ts)
  match t with
  | ⟨.word "x",_⟩::t =>
    let t ← take [.word "x"] (← arrow t)
    pure (.result .nestedArrow,← AsyncFromSync.finish t)
  | _ =>
    let t ← take [.word "function",.lp,.rp,.lc,.rc] t
    pure (.result .nestedFunction,← AsyncFromSync.finish t)

def throws := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def caught := take [.semi,.rc,.rp,.semi]

def member : Reader RestrictedKey
  | ⟨.word "caller",_⟩::t => some (.caller,t)
  | ⟨.word "arguments",_⟩::t => some (.arguments,t)
  | _ => none

def quoted (t : Tokens) : Option (RestrictedKey × Tokens) := do
  let (name,t) ← textToken t
  if name = ascii "caller" then pure (.caller,t)
  else if name = ascii "arguments" then pure (.arguments,t)
  else none

def property : Reader Action := fun ts => do
  let t ← take [.word "arrowFn",.dot,.word "hasOwnProperty",.lp] (← assertion ts)
  let (k,t) ← quoted t
  let (expect,t) ← booleanToken (← take [.rp,.comma] t)
  let (message,t) ← textToken (← take [.comma] t)
  pure (.own k expect message,← take [.rp,.semi] t)

def failed : Reader Action := fun ts => do
  let t ← throws ts
  match t with
  | ⟨.word "return",_⟩::_ =>
    let t ← AsyncFromSync.start "return" t
    let (k,t) ← member (← take [.word "arrowFn",.dot] t)
    pure (.get k,← caught t)
  | _ =>
    let (k,t) ← member (← take [.word "arrowFn",.dot] t)
    pure (.put k,← caught (← take [.eq,.lc,.rc] t))

def action : Reader Action := fun t => property t <|> failed t

def named : Reader Program := fun ts => do
  let t ← empty (← take [.word "var",.word "arrowFn",.eq] ts)
  let t ← take [.semi] t
  let (acts,t) ← many action (t.length+1) t
  guard (!acts.isEmpty)
  pure (.restriction acts,t)

def constructor : Reader Probe := fun ts => do
  let t ← grouped (← take [.word "new"] (← throws ts))
  pure (⟨.construct,.typeError⟩,← caught t)

def extensible : Reader Probe := fun ts => do
  let t ← empty (← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp] ts)
  pure (⟨.extensible,.primitive (.flag true)⟩,← take [.rp,.rp,.semi] t)

def compare : Reader Probe := fun ts => do
  let t ← assertion ts
  match t with
  | ⟨.word "typeof",_⟩::t =>
    let (e,t) ← textToken (← take [.comma] (← grouped t))
    pure (⟨.typeOf,.primitive (.text e)⟩,← take [.rp,.semi] t)
  | ⟨.word "Object",_⟩::t =>
    let t ← empty (← take [.dot,.word "getPrototypeOf",.lp] t)
    let t ← take [.rp,.comma,.word "Function",.dot,.word "prototype",.rp,.semi] t
    pure (⟨.parent,.object 1⟩,t)
  | _ =>
    let t ← grouped (← take [.str (ascii "prototype"),.word "in"] t)
    let (e,t) ← booleanToken (← take [.comma] t)
    pure (⟨.hasPrototype,.primitive (.flag e)⟩,← take [.rp,.semi] t)

def probe : Reader Probe := fun ts => compare ts <|> extensible ts <|> constructor ts

def script : Reader Program
  | t@(⟨.word "x",_⟩::_) => lookahead t
  | t@(⟨.word "var",_⟩::_) => named t
  | t => do
    let (ps,t) ← many probe (t.length+1) t
    guard (!ps.isEmpty)
    pure (.inspections ps,t)
end Read

end JsProof.Test262.ArrowShape
