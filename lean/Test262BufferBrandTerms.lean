import Test262BufferBrandLex

/-!
Factor receiver tables, feature gates, observable hooks and assertion code into a shared grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBrand
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)

open JsProof.Test262.Runtime (Lexeme Tokens)

namespace Read

abbrev Parts := List Lexeme

def ab : Parts := [.word "ArrayBuffer",.dot,.word "prototype"]

def ref (m : Method) := ab ++ [.dot,.word m.name]

def label (m : Method) := if m = .getter then "getter" else "fn"

def head (m : Method) : Parts :=
  let rhs := if m = .getter then
    [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ++ ab ++
      [.comma,txt "immutable",.rp,.dot,.word "get"]
  else ref m
  [.word "var",.word (label m),.eq] ++ rhs ++ [.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "typeof",.word (label m),.comma,txt "function",.comma,
    txt (if m = .getter then "Getter must exist." else "Method must exist."),.rp,.semi]

def reset : Parts := [.word "calls",.eq,.lb,.rb,.semi]

def hook (x : String) (n : Nat) : Parts :=
  [.lc,.word "valueOf",.lp,.rp,.lc,.word "calls",.dot,.word "push",.lp,
    txt (x ++ ".valueOf"),.rp,.semi,.word "return",.number n,.semi,.rc,.rc]

def declared (x : String) (n : Nat) : Parts :=
  [.word "var",.word x,.eq] ++ hook x n ++ [.semi]

def setup : Method → Group → Parts
  | .getter,_ => []
  | .slice,_ => [.word "var"] ++ reset ++ declared "start" 0 ++ declared "end" 1
  | .transfer,.shared => [.word "var"] ++ reset
  | .transfer,_ => [.word "var"] ++ reset ++ declared "newLength" 1

def row (title : String) (term : Parts) := [.lb,txt title,.comma] ++ term ++ [.rb]

def objectRows : Parts :=
  row "plain object" [.lc,.rc] ++ [.comma] ++ row "array" [.lb,.rb] ++ [.comma] ++
  row "function" [.word "function",.lp,.rp,.lc,.rc] ++ [.comma] ++
  row "ArrayBuffer.prototype" ab ++ [.comma] ++
  row "TypedArray" [.word "new",.word "Int8Array",.lp,.number 8,.rp] ++ [.comma] ++
  row "DataView" [.word "new",.word "DataView",.lp,.word "new",.word "ArrayBuffer",.lp,
    .number 8,.rp,.comma,.number 0,.rp]

def feature (x : String) (extra : Parts) : Parts :=
  [.word "typeof",.word x,.same,txt "undefined"] ++ extra ++
  [.word "?",.word "undefined",.colon]

def primitiveRows (m : Method) : Parts :=
  let s := txt (if m = .getter then "s" else "1")
  row "undefined" [.word "undefined"] ++ [.comma] ++ row "null" [.word "null"] ++ [.comma] ++
  row "number" [.number 42] ++ [.comma] ++ row "string" [txt "1"] ++ [.comma] ++
  row "true" [.word "true"] ++ [.comma] ++ row "false" [.word "false"] ++ [.comma] ++
  feature "Symbol" [] ++ row "unique symbol" [.word "Symbol",.lp,s,.rp] ++ [.comma] ++
  feature "Symbol" [.word "||",.bang,.word "Symbol",.dot,.word "for"] ++
  row "registered symbol" [.word "Symbol",.dot,.word "for",.lp,s,.rp] ++ [.comma] ++
  feature "BigInt" [] ++ row "bigint" [.word "BigInt",.lp,.number 1,.rp]

def values (m : Method) (g : Group) : Parts :=
  [.word "var",.word "badReceivers",.eq,.lb] ++
  (if g = .objects then objectRows else primitiveRows m) ++ [.rb,.semi]

def target (k : String) (n : Nat) : Parts :=
  [.word "var",.word k,.eq,.word "badReceivers",.lb,.word "i",.rb,.lb,.number n,.rb,.semi]

def loop (g : Group) (m : Method := .getter) : Parts :=
  [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "<",
    .word "badReceivers",.dot,.word "length",.semi,.word "i",.increment,.rp,.lc] ++
  (if g = .primitives ∧ m = .getter then [.word "if",.lp,.bang,.word "badReceivers",.lb,.word "i",.rb,
    .rp,.word "continue",.semi] else []) ++ target "label" 0 ++ target "value" 1

def args : Method → Parts
  | .getter => []
  | .slice => [.word "start",.comma,.word "end"]
  | .transfer => [.word "newLength"]

def borrowed (m : Method) (shared : Bool) : Parts :=
  [.word (label m),.dot,.word "call",.lp,.word (if shared then "sab" else "value")] ++
  (if m = .getter then [] else [.comma] ++
    (if shared && m = .transfer then hook "newLength" 1 else args m)) ++ [.rp]

def throws (expression msg : Parts) : Parts :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc] ++ expression ++ [.semi,.rc] ++ msg ++ [.rp,.semi]

def empty (m : Method) (msg : Parts) : Parts :=
  if m = .getter then [] else
    [.word "assert",.dot,.word "compareArray",.lp,.word "calls",.comma,.lb,.rb,.comma] ++
    msg ++ [.rp,.semi]

def iteration (m : Method) : Parts :=
  (if m = .getter then [] else reset) ++ throws (borrowed m false) [.comma,.word "label"] ++
  empty m [txt "[",.plus,.word "label",.plus,
    txt " receiver] Must verify internal slots before reading arguments."] ++ [.rc]

def extra (m : Method) (prototype : Bool) : Parts :=
  let expr := if prototype then
    ref m ++ (if m = .getter then [] else [.lp] ++ args m ++ [.rp])
  else [.word (label m),.lp] ++ args m ++ [.rp]
  let msg := if prototype then
    (if m = .getter then "invoked as prototype property access" else "invoked as prototype method")
  else "invoked as function"
  (if m = .getter then [] else reset) ++ throws expr [.comma,txt msg] ++
    empty m [txt ("[" ++ msg ++ "] Must verify internal slots before reading arguments.")]

def suite (m : Method) : Group → Parts
  | .shared =>
    [.word "var",.word "sab",.eq,.word "new",.word "SharedArrayBuffer",.lp,.number 4,.rp,
      .semi] ++ throws (borrowed m true) [] ++
    empty m [txt "Must verify non-SharedArrayBuffer receiver before reading arguments."]
  | g =>
    values m g ++ loop g m ++ iteration m ++
      (if g = .objects then extra m true ++ extra m false else [])

def terms (p : Program) : Parts := head p.method ++ setup p.method p.group ++ suite p.method p.group

end Read

end JsProof.Test262.BufferBrand
