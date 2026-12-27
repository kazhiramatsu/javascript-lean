import Test262KeyedEachBodyRead

/-!
Full statement selection with mandatory terminators. The outer store
can only hold inert data objects, native collections, symbols and the
one separately represented callback. Strictness-dependent this tests
are never collapsed into a single execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (Brand Binding Leaf)
open Keyed (Entry)

namespace Read
open KeyedTable.Read (take word name label kind leaf Reader datum)

def callback : Reader Callback := fun t => do
  if let some t := take [.word "callback"] t then return (.named,t)
  if let some (fn,t) := closure t then return (.inlineFn fn,t)
  let (v,t) ← leaf t
  match v with
  | .literal .. | .blank | .emptyArray | .symbol .. | .intern .. | .wellKnown .. =>
    return (.noncallable v,t)
  | _ => none

def receiver : Reader String := oneOf ["thisArg","usurper","expectedThis"]

def call : Reader Call := fun t => do
  let (x,t) ← name t
  let (fn,t) ← callback (← take [.dot,.word "forEach",.lp] t)
  if let some t := take [.rp] t then return (⟨x,fn,none⟩,t)
  let (arg,t) ← receiver (← take [.comma] t)
  return (⟨x,fn,some arg⟩,← take [.rp] t)

def catches : Reader Command := fun t => do
  let (err,t) ← fault (← take [.word "assert",.dot,.word "throws",.lp] t)
  let (c,t) ← call (← take [.comma,.word "function",.lp,.rp,.lc] t)
  if let .inlineFn fn := c.callback then guard (fn.params != .arrow)
  return (.invoke c (.raises err),← label (← take [.semi,.rc] t))

def actual : Reader Actual := fun t => do
  if let some (x,t) := oneOf ["count","counter"] t then return (.counter x,t)
  if let some t := take [.word "result",.dot] t then
    let (f,t) ← oneOf ["key","value","thisArg"] t
    return (.property "result" f,t)
  let (x,t) ← oneOf ["expects","results","_this"] t
  if let some t := take [.dot,.word "length"] t then return (.length x,t)
  let ⟨.decimal i,_,_⟩::t ← take [.lb] t | none
  guard (decide (i < 128))
  let t ← take [.rb] t
  if let some t := take [.dot] t then
    let (f,t) ← oneOf ["key","value","thisArg"] t
    return (.indexed x i (some f),t)
  return (.indexed x i none,t)

def observation : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  if let some (c,t) := call t then
    return (.invoke c .undef,← label (← take [.comma,.word "undefined"] t))
  let (a,t) ← actual t
  let t ← take [.comma] t
  if let some t := take [.word "this"] t then return (.observe a .scriptThis,← label t)
  if let some (x,t) := receiver t then return (.observe a (.outer x),← label t)
  let (v,t) ← leaf t
  return (.observe a (.leaf v),← label t)

def assign (b : Binding) : Reader Command := fun t => do
  if let some t := take [.word "result",.eq] t then
    if let some t := take [.word "results",.dot,.word "pop",.lp,.rp] t then return (.pop b,t)
    let (c,t) ← call t
    return (.invoke c (.result b),t)
  let (x,t) ← oneOf ["expects","results","_this"] t
  let (vs,t) ← KeyedTable.Read.items datum .rb 40 (← take [.eq,.lb] t)
  return (.array b x vs,t)

def declare : Reader Command := fun t => do
  if let some t := take [.word "callback",.eq] t then
    let (f,t) ← closure t
    return (.callback f,t)
  if let some t := take [.word "globalObject",.eq,.word "this"] t then return (.saveThis,t)
  if let some (x,t) := receiver t then return (.receiver x,← take [.eq,.lc,.rc] t)
  if let some (x,t) := oneOf ["count","counter"] t then
    return (.counter x,← take [.eq,.decimal 0] t)
  if let some (x,t) := name t then
    if let some t := take [.eq,.word "new",.word "Set",.lp,.word "expects",.rp] t then
      return (.fromArray x,t)
    if let some (⟨.decimal n,_,_⟩::t) := take [.eq,.word "Symbol",.lp] t then
      guard (decide (n < 1000))
      let e := KeyedTable.Expr.mk (.leaf (.symbol (some (GeneratorMeta.ascii (toString n))))) []
      return (.regular (.bind .mutableVar x e),← take [.rp] t)
  assign .mutableVar t

def command : Reader Command := fun t => do
  if let some t := take [.word "var"] t then
    if let some cmd := declare t then return cmd
  if let some cmd := catches t <|> observation t <|> assign .update t then return cmd
  if let some (c,t) := call t then return (.invoke c .normal,t)
  let (e,t) ← KeyedTable.Read.ordinary t
  return (.regular e,t)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← command t
    return x::(← commands n (← take [.semi] t))

end Read

def parse (t : Tokens) : Option Program := do
  let xs ← Read.commands 100 t
  guard (xs.any Command.calls && xs.any Command.observes)
  return ⟨xs⟩
end JsProof.Test262.KeyedEach
