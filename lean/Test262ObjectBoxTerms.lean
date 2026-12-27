import Test262ObjectBoxSyntax

/-!
The closed Script subset has explicit primitive literals, non-sparse
arrays, own data fields and nullary functions returning one literal.
Read constructor and prototype identities before resolving local names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)
open ProxyOrigin.Read (sameLine)

def constant : String → Option Number
  | "MIN_VALUE" => some (.ofBits 1)
  | "MAX_VALUE" => some (.ofBits 0x7fefffffffffffff)
  | "POSITIVE_INFINITY" => some .posInfinity
  | "NEGATIVE_INFINITY" => some .negInfinity
  | "NaN" => some .nan
  | _ => none

def unsigned : Reader V
  | ⟨.word "#big",_⟩::⟨.number n,_⟩::t => some (.primitive (.big n),t)
  | ⟨.tenths coeff digits,_⟩::t => do
    guard (digits ≤ 20)
    return (.primitive (.number (← Decimal.ofRatio false coeff (10^digits))),t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word x,_⟩::t => do
    return (.primitive (.number (← constant x)),t)
  | ⟨.word "void",_⟩::⟨.number 0,_⟩::t => some (.undef,t)
  | t => ProxyOrigin.Read.literal t

def literal (t : Tokens) : Option (V × Tokens) := do
  if let some t := take [.minus] t then
    let (v,t) ← unsigned t
    match v with
    | .primitive (.number x) => return (.primitive (.number x.negate),t)
    | .primitive (.big z) => return (.primitive (.big (-z)),t)
    | _ => none
  unsigned t

def ctor : Reader Brand
  | ⟨.word "Object",_⟩::t => some (.ordinary,t)
  | ⟨.word "Function",_⟩::t => some (.function,t)
  | ⟨.word "Array",_⟩::t => some (.array,t)
  | ⟨.word "Number",_⟩::t => some (.number,t)
  | ⟨.word "Boolean",_⟩::t => some (.boolean,t)
  | ⟨.word "String",_⟩::t => some (.string,t)
  | ⟨.word "Symbol",_⟩::t => some (.symbol,t)
  | ⟨.word "BigInt",_⟩::t => some (.bigint,t)
  | _ => none

def property : Reader Key
  | ⟨.word x,_⟩::t => do guard (idStartSafe x); return (key x,t)
  | ⟨.str k,_⟩::t => some (.string k,t)
  | ⟨.number n,_⟩::t => some (Assign.indexKey n,t)
  | _ => none
where
  idStartSafe (s : String) := (bytes s).head?.any idStart

def fields : Nat → Reader (List (Key × V))
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (prop,t) ← property t
    guard (prop ≠ key "__proto__")
    let (v,t) ← literal (← take [.colon] t)
    if let some t := take [.rc] t then return ([(prop,v)],t)
    let (more,t) ← fields fuel (← take [.comma] t)
    return ((prop,v)::more,t)

def literals (stop : Runtime.Lexeme) : Nat → Reader (List V)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [stop] t then return ([],t)
    let (v,t) ← literal t
    if let some t := take [stop] t then return ([v],t)
    let (more,t) ← literals stop fuel (← take [.comma] t)
    return (v::more,t)

def functionBody (t : Tokens) : Option (V × Tokens) := do
  let t ← take [.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (v,t) ← literal t
  return (v,← take [.rc] ((take [.semi] t).getD t))

def primary (t : Tokens) : Option (Term × Tokens) := do
  if let some (v,t) := literal t then return (.literal v,t)
  if let some t := take [.word "Symbol",.lp] t then
    if let some t := take [.rp] t then return (.symbol,t)
    let ⟨.str _,_⟩::t := t | none
    return (.symbol,← take [.rp] t)
  if let some t := take [.word "function"] t then
    let (fn,t) := match name t with
      | some (x,rest) => (some x,rest)
      | none => (none,t)
    let (v,t) ← functionBody t
    return (.lambda fn v,t)
  if let some t := take [.lc] t then
    let (props,t) ← fields (t.length+1) t
    return (.object props,t)
  if let some t := take [.lb] t then
    let (items,t) ← literals .rb (t.length+1) t
    return (.array items,t)
  if let some t := take [.word "this",.dot,.word "Object"] t then
    return (.global .ordinary,t)
  if let some (b,t) := ctor t then return (.global b,t)
  let (x,t) ← name t
  return (.binding x,t)
end Read
end JsProof.Test262.ObjectBox
