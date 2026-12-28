import Test262IteratorPropsSyntax

/-!
The identity loop is closed over its array, the dispose callback
records its arguments length, and property assertions inspect
their exact source fields. No trailing statements are discarded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

namespace Read
open IteratorStream.Read (checkStart)

def leaf : Reader Leaf := fun t => do
  if let some t := take [.lc,.rc] t then return (.freshObject,t)
  if let some t := take [.word "Symbol",.lp,.rp] t then return (.freshSymbol,t)
  let (v,t) ← datum t
  return (.primitive v,t)

def identity (t : Tokens) : Option Program := do
  let (.false,t) ← bracket (← take [.word "const",.word "getIterator",.eq] t) | none
  let (xs,t) ← IteratorStream.Read.list leaf (← take [.semi,.word "const",.word "thisValues",.eq] t)
  let t ← take [.semi,.word "for",.lp,.word "const",.word "thisValue",.word "of",
    .word "thisValues",.rp,.lc] t
  let [] ← take [.word "getIterator",.dot,.word "call",.lp,.word "thisValue",.rp,.comma,
    .word "thisValue",.rp,.semi,.rc] (← checkStart t) | none
  return .identity xs

def probe (t : Tokens) : Option Program := do
  let t ← checkStart t
  if let some t := take [.word "typeof"] t then
    let (draft,t) ← bracket t
    let (expected,t) ← text (← take [.comma] t)
    let [] ← take [.rp,.semi] t | none
    return .callable draft expected
  let (.true,t) ← bracket t | none
  let (d,t) ← datum (← take [.lp,.rp,.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .dispose d

def calls (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "iter",.eq,.word "Object",.dot,.word "create",
    .lp,.word "IteratorPrototype",.rp,.semi] t
  let (called,t) ← boolean (← take [.word "var",.word "returnCalled",.eq] t)
  let (count,t) ← KeyedTable.Read.number (← take [.semi,.word "var",.word "argumentCount",.eq] t)
  let t ← take [.semi,.word "iter",.dot,.word "return",.eq,.word "function",.lp,.rp,.lc,
    .word "argumentCount",.eq,.word "arguments",.dot,.word "length",.semi,
    .word "returnCalled",.eq,.word "true",.semi,.word "return",.lc,.word "done",.colon] t
  let (done,t) ← boolean t
  let t ← take ([.rc,.semi,.rc,.semi,.word "iter",.lb] ++ symbol "dispose" ++
    [.rb,.lp,.rp,.semi]) t
  let (ec,t) ← boolean (← take [.word "returnCalled",.comma] (← checkStart t))
  let t ← checkStart (← take [.rp,.semi] t)
  let (en,t) ← KeyedTable.Read.number (← take [.word "argumentCount",.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .calls ⟨called,count,done,ec,en⟩

def methods (t : Tokens) : Option Program := do
  let t ← declareProto false t
  verify t <|> identity t <|> probe t <|> calls t

def property : Site → List KeyedTable.Read.Atom
  | .constructor => [.word "constructor"]
  | .tag => [.lb] ++ symbol "toStringTag" ++ [.rb]

def member : Site → List KeyedTable.Read.Atom
  | .constructor => [.dot,.word "constructor"]
  | .tag => property .tag

def expected : Reader Expected := fun t => do
  if let some t := take [.word "Iterator"] t then return (.constructor,t)
  let (d,t) ← datum t
  return (.literal d,t)

def observation (s : Site) : Reader Observation := fun t => do
  let (a,t) ← expected (← take ([.word "Iterator",.dot,.word "prototype"] ++ member s ++
    [.comma]) (← checkStart t))
  let t ← checkStart (← take [.rp,.semi] t)
  let (b,t) ← expected (← take [.word "get",.dot,.word "call",.lp,.rp,.comma] t)
  return (⟨a,b⟩,← take [.rp,.semi] t)

def trial (s : Site) : Reader Trial := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow] t
  if let some t := take ([.word "IteratorPrototype"] ++ member s ++ [.eq]) t then
    let (w,t) ← text t
    return (.assignHome w,← take [.rp,.semi] t)
  let t ← take [.word "set",.dot,.word "call",.lp] t
  if let some t := take [.word "IteratorPrototype",.comma] t then
    let (w,t) ← text t
    return (.callHome w,← take [.rp,.rp,.semi] t)
  let (v,t) ← datum t
  let (w,t) ← text (← take [.comma] t)
  return (.callPrimitive v w,← take [.rp,.rp,.semi] t)

def trials (s : Site) : Nat → Reader (List Trial)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (x,t) := trial s t | return ([],t)
    let (xs,t) ← trials s n t
    return (x::xs,t)

def target (s : Site) (x : String) (t : Tokens) : Option Tokens := do
  take ([.word x] ++ member s ++ [.comma,.word "sentinel",.rp,.semi]) (← checkStart t)

def writes (t : Tokens) : Option Program := do
  let t ← take [.word "let",.word "sentinel",.eq] (← declareProto true t)
  let (sentinel,t) ← match take [.lc,.rc] t with
    | some rest => some (none,rest)
    | none => do
      let (v,t) ← text t
      pure (some v,t)
  let (s,t) ← descriptor (← take [.semi,.word "let",.lc,.word "get",.comma,.word "set",.rc,.eq] t)
  let (one,t) ← observation s t
  let (bad,t) ← trials s 9 t
  let (two,t) ← observation s t
  let t ← take ([.word "let",.word "FakeGeneratorPrototype",.eq,.word "Object",.dot,
    .word "create",.lp,.word "IteratorPrototype",.rp,.semi,.word "Object",.dot,.word "freeze",
    .lp,.word "IteratorPrototype",.rp,.semi,.word "FakeGeneratorPrototype"] ++ member s ++
    [.eq,.word "sentinel",.semi]) t
  let (three,t) ← observation s (← target s "FakeGeneratorPrototype" t)
  let t ← take ([.word "let",.word "o",.eq,.lc] ++ property s ++
    [.colon,.word "sentinel",.plus]) t
  let (value,t) ← text t
  let t ← take [.rc,.semi,.word "set",.dot,.word "call",.lp,.word "o",.comma,.word "sentinel",
    .rp,.semi] t
  let (four,[]) ← observation s (← target s "o" t) | none
  return .write ⟨s,sentinel,one,bad,two,three,value,four⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.staticMethod t <|> Read.methods t <|> Read.inspect t <|> Read.writes t
end JsProof.Test262.IteratorProps
