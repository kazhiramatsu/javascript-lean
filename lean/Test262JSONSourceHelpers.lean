import Test262JSONSourceLex

/-! Check both local helpers, including their parameter bindings, the
callback's source index, key names and attributes. Diagnostics are
literal text or interpolate only a supplied primitive string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONSourceHelpers
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open GeneratorMeta (ascii)

structure Names where
  keys : String
  factory : String

def compare (obj method : String) (ts : Input) :=
  consume [.word "assert",.dot,.word "compareArray",.lp,.word "Object",.dot,
    .word method,.lp,.word obj,.rp,.comma] ts

def compareBody : Reader String
  | .word "function" :: .word name :: .lp :: .word obj :: .comma :: .word props ::
      .comma :: .word message :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [name,obj,props,message])
    let ts ← compare obj "getOwnPropertyNames" ts
    let ts ← consume [.word props,.comma,.word "#template",.word message,.rp,.semi] ts
    let ts ← compare obj "getOwnPropertySymbols" ts
    let ts ← consume [.lb,.rb,.comma,.word "#template",.word message,.rp,.semi,.rc] ts
    return (name,ts)
  | _ => none

def basic (ctx : String) (ts : Input) : Option Input := do
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word ctx,.comma,.str (ascii "object")] ts
  let ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word ctx,.rp,.comma,.word "Object",.dot,
    .word "prototype"] (← finish ts)
  finish ts

def keyList (fn ctx : String) (present : Bool) (ts : Input) : Option Input := do
  let ts ← consume [.word fn,.lp,.word ctx,.comma,.lb] ts
  let ts ← if present then consume [.str (ascii "source"),.rb] ts else consume [.rb] ts
  let .comma :: .str _ :: .rp :: .semi :: ts := ts | none
  return ts

def source (ctx list index : String) (ts : Input) : Option Input := do
  let ts ← consume [.word "verifyProperty",.lp,.word ctx,.comma,.str (ascii "source"),
    .comma,.lc,.word "value",.colon,.word list,.lb,.word index,.increment,.rb,
    .comma,.word "configurable",.colon,.word "true",.comma,.word "enumerable",.colon,
    .word "true",.comma,.word "writable",.colon,.word "true"] ts
  let ts ← consume [.comma,.rc] ts <|> consume [.rc] ts
  consume [.comma,.lc,.word "restore",.colon,.word "true",.rc,.rp,.semi] ts

def bind (keys : String) : Reader Names
  | .word "function" :: .word fn :: .lp :: .word list :: .rp :: .lc ::
      .word "let" :: .word index :: .eq :: .number 0 :: .semi ::
      .word "return" :: .word "function" :: .word inner :: .lp ::
      .word key :: .comma :: .word value :: .comma :: .word ctx :: .rp :: .lc :: ts => do
    guard (BoundInvocation.distinct [keys,fn,list,index,inner,key,value,ctx])
    let ts ← basic ctx ts
    let ts ← consume [.word "if",.lp,.word list,.lb,.word index,.rb,.word "#strictNe",
      .word "undefined",.rp,.lc] ts
    let ts ← source ctx list index (← keyList keys ctx true ts)
    let ts ← keyList keys ctx false (← consume [.rc,.word "else",.lc] ts)
    let ts ← consume [.word index,.increment,.semi,.rc,.word "return",.word value,.semi,
      .rc,.semi,.rc] ts
    return (⟨keys,fn⟩,ts)
  | _ => none

def helpers (ts : Input) : Option (Names × Input) := do
  let (name,ts) ← compareBody ts
  bind name ts

def expected : Nat → Reader JSONContext.Sources
  | 0,_ => none
  | _+1,.rb :: tail => some ([],tail)
  | _+1,.str s :: .rb :: tail => some ([some s],tail)
  | _+1,.word "undefined" :: .rb :: tail => some ([none],tail)
  | n+1,.str s :: .comma :: tail => do
    let (rest,tail) ← expected n tail
    return (some s :: rest,tail)
  | n+1,.word "undefined" :: .comma :: tail => do
    let (rest,tail) ← expected n tail
    return (none :: rest,tail)
  | _,_ => none

def parseCall (factory : String) (ts : Input) :
    Option ((Values.Text × JSONContext.Sources) × Input) := do
  let .str body :: ts ← consume [.word "JSON",.dot,.word "parse",.lp] ts | none
  let ts ← consume [.comma,.word factory,.lp,.lb] ts
  let (wanted,ts) ← expected 4097 ts
  return ((body,wanted),← consume [.rp,.rp] ts)

end JsProof.Test262.JSONSourceHelpers
