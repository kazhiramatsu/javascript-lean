import Test262KeyedEffectsSyntax

/-!
Read observer callbacks and assertion data separately. Retain every
log operand at its original get, call, coercion or iterator operation.
Each lexical block resets the shared log before its two observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open KeyedTable.Read (Reader take word number)
open KeyedCombine.Read (array)
open KeyedLike.Read (thrown)

def traced : Reader Traced := fun t => do
  let (values,t) ← array (← take [.word "function",.word "observableIterator",.lp,.rp,.lc,
    .word "let",.word "values",.eq] t)
  let t ← take [.semi,.word "let",.word "index",.eq,.decimal 0,.semi,
    .word "return",.lc,.word "get",.word "next",.lp,.rp,.lc] t
  let (a,t) ← push t
  let (b,t) ← push (← take [.word "return",.word "function",.lp,.rp,.lc] t)
  let (c,t) ← push (← take [.word "return",.lc,.word "get",.word "done",.lp,.rp,.lc] t)
  let t ← take [.word "return",.word "index",.word ">=",.word "values",.dot,.word "length",
    .semi,.rc,.comma,.word "get",.word "value",.lp,.rp,.lc] t
  let (d,t) ← push t
  let t ← KeyedScan.postfixInc (← take [.word "return",.word "values",.lb,.word "index"] t)
  let t ← take [.rb,.semi,.rc,.comma,.rc,.semi,.rc,.semi,.rc,.comma,.rc,.semi,.rc] t
  return (⟨values,a,b,c,d⟩,t)

def counterSize : Reader (Number × Text × Text) := fun t => do
  let (one,t) ← push (← take [.word "get",.word "size",.lp,.rp,.lc] t)
  let (two,t) ← push (← take [.word "return",.lc,.word "valueOf",.colon,.word "function",
    .lp,.rp,.lc] t)
  let (n,t) ← number (← take [.word "return"] t)
  return ((n,one,two),← take [.semi,.rc,.comma,.rc,.semi,.rc] t)

def counterHas : Reader (Text × Has) := fun t => do
  let (a,t) ← push (← take [.word "get",.word "has",.lp,.rp,.lc] t)
  let t ← take [.word "return",.word "function",.lp] t
  let param := take [.word "v"] t
  let t ← take [.rp,.lc] (param.getD t)
  if let some t := thrown t then return ((a,{}),← take [.semi,.rc] t)
  guard param.isSome
  let (b,t) ← push t
  let (body,t) ← hasValue t
  return ((a,{before := [.log b],fallback := body}),← take [.semi,.rc] t)

def counterKeys (trace : Option Traced) : Reader (Text × List Edit × Feed) := fun t => do
  let (a,t) ← push (← take [.word "get",.word "keys",.lp,.rp,.lc] t)
  let t ← take [.word "return",.word "function",.lp,.rp,.lc] t
  if let some t := thrown t then return ((a,[],.forbidden),← take [.semi,.rc] t)
  let some body := trace | none
  let (b,t) ← push t
  let t ← take [.word "return",.word "observableIterator",.lp,.rp,.semi,.rc,.semi,.rc] t
  return ((a,[.log b],.tracing body),t)

def expected : Reader (List Text) := fun t => do
  let (log,t) ← labels (← take [.word "const",.word "expectedOrder",.eq] t)
  return (log,← take [.semi] t)

def observation (shared : Option (List Text)) : Reader Exercise := fun t => do
  let t ← take [.lc,.word "observedOrder",.eq,.lb,.rb,.semi] t
  let (xs,t) ← base "s1" t
  let t ← take [.word "const",.word "s2",.eq,.word "new",.word "MySetLike",.lp,.rp,.semi] t
  let ((out,op),t) ← call "s1" "s2" t
  let (log,t) ← match shared with
    | some log => some (log,t)
    | none => expected t
  let (expected,t) ←
    if let some t := compareHead out t then do
      let (vs,t) ← array t
      pure (Expected.array vs,← take [.rp,.semi] t)
    else do
      let (b,t) ← boolResult out t
      pure (Expected.bool b,t)
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "observedOrder",.comma,
    .word "expectedOrder",.rp,.semi,.rc] t
  return (⟨xs,op,expected,.order log⟩,t)

def many (reader : Reader Exercise) : Nat → Tokens → Option (List Exercise)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (ex,t) ← reader t
    return ex::(← many reader n t)

def ordered (t : Tokens) : Option Program := do
  let t ← take [.word "let",.word "observedOrder",.eq,.lb,.rb,.semi] t
  let (trace,t) := match traced t with
    | some (r,t) => (some r,t)
    | none => (none,t)
  let t ← take [.word "class",.word "MySetLike",.lc] t
  let ((n,p,q),t) ← counterSize t
  let ((a,f),t) ← counterHas t
  let ((b,w,g),t) ← counterKeys trace t
  let t ← take [.rc] t
  -- An outer lexical binding is shared by every observer. With no
  -- outer binding, each block must declare its own expected log.
  let (shared,t) := match expected t with
    | some (log,rest) => (some log,rest)
    | none => (none,t)
  let body ← many (observation shared) 12 t
  guard (!body.isEmpty)
  return ⟨⟨n,some (p,q),some [.log a],f,some [.log b],w,g⟩,body⟩

end Read
end JsProof.Test262.KeyedEffects
