import Test262SymbolDescriptorProbe

/-! Only literal descriptor fields are admitted, in any order. Repeated
fields, free aliases, unverified options and trailing effects fail closed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.SymbolDescriptor
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)

structure Fields where
  value : Option Values.Datum := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

def flag : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def field (f : Fields) : Reader Fields
  | .word "value" :: .colon :: xs => do
    guard f.value.isNone
    let (v,tail) ← BigIntConversion.Parser.literal xs
    return ({f with value := some v},tail)
  | .word "writable" :: .colon :: xs => do
    guard f.writable.isNone
    let (v,tail) ← flag xs
    return ({f with writable := some v},tail)
  | .word "enumerable" :: .colon :: xs => do
    guard f.enumerable.isNone
    let (v,tail) ← flag xs
    return ({f with enumerable := some v},tail)
  | .word "configurable" :: .colon :: xs => do
    guard f.configurable.isNone
    let (v,tail) ← flag xs
    return ({f with configurable := some v},tail)
  | _ => none

def readFields : Nat → Fields → Tokens → Option Fields
  | _,f,[.rc,.rp,.semi] | _,f,[.rc,.rp] => some f
  | 0,_,_ => none
  | n+1,f,xs => do
    let (next,tail) ← field f xs
    match tail with
    | .comma :: rest => readFields n next rest
    | [.rc,.rp,.semi] | [.rc,.rp] => return next
    | _ => none

def finish (target : Target) : Tokens → Option Program
  | .comma :: .lc :: xs => do
    let f ← readFields 4 {} xs
    return ⟨target,f.value,f.writable,← f.enumerable,← f.configurable⟩
  | _ => none

def dataTarget : Tokens → Option Program
  | .word "verifyProperty" :: .lp :: .word "Symbol" :: .dot :: .word "prototype" ::
    .comma :: .word "Symbol" :: .dot :: .word "toPrimitive" :: xs =>
    finish (.data .method) xs
  | .word "verifyProperty" :: .lp :: .word "Symbol" :: .dot :: .word "prototype" ::
    .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: .comma :: .text key :: xs => do
    if key = Assignments.ascii "length" then finish (.data .arity) xs
    else if key = Assignments.ascii "name" then finish (.data .name) xs
    else none
  | _ => none

def item (name : String) : Reader Field
  | .word idn :: .dot :: .word "set" :: .comma :: rest =>
    if name = idn then some (.setter,rest) else none
  | .word idn :: .dot :: .word "writable" :: .comma :: rest =>
    if name = idn then some (.writable,rest) else none
  | .word "typeof" :: .word idn :: .dot :: .word "get" :: .comma :: rest =>
    if name = idn then some (.getterType,rest) else none
  | _ => none

def probes (name : String) : Nat → List Probe → Tokens → Option Program
  | _,rev,.word "verifyProperty" :: .lp :: .word "Symbol" :: .dot :: .word "prototype" ::
      .comma :: .text key :: xs => do
    guard (key = Assignments.ascii "description")
    finish (.accessor rev.reverse) xs
  | n+1,rev,.word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (k,rest) ← item name xs
    let (v,tail) ← BigIntConversion.Parser.literal rest
    probes name n (⟨k,v⟩ :: rev) (← BigIntMethod.Parser.close none tail)
  | _,_,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word "Symbol" :: .dot ::
    .word "prototype" :: .comma :: .text key :: .rp :: .semi :: xs => do
    guard (Realm.scriptIdentifier name ∧ key = Assignments.ascii "description")
    probes name xs.length [] xs
  | xs => dataTarget xs

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map (·.kind))

end JsProof.Test262.SymbolDescriptor
