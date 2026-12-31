import Test262SmTypedShadowCopy
import Test262SmTypedShadowWalk
import Test262SmGeneratorSyntax

/-!
Match the loop including both done assertions and consume each typed constructor, property descriptor, expected count, copy offset and replacement of the iterator's next method. Enforce both line restrictions on postfix increment and throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '<','<'::_ | '<','='::_ | '<','!'::_ => none
  | '<',rest => some (.symbol (.word "<"),rest)
  | _,_ => SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

structure Program where
  live : Counter
  empty : Counter
  copy : Copy
  peer : Counter
  deriving Lean.ToExpr

def callNext (b : Bool) := take [.word "assert",.dot,.word "sameValue",.lp,.word "iterator",
  .dot,.word "next",.lp,.rp,.dot,.word "done",.comma,.word (if b then "true" else "false"),.rp,.semi]

def countFn (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "testIterationCount",.lp,.word "iterator",.comma,
    .word "expectedLength",.rp,.lc,.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<",.word "expectedLength",.semi,.word "i"] ts
  let t ← take [.increment,.rp] (← tight t)
  take [.rc] (← callNext true (← callNext false t))

def sized : Tokens → Option (Nat × Tokens)
  | ⟨.rp,_⟩::t => some (0,t)
  | t => do
    let (n,t) ← numberToken t
    pure (n,← take [.rp] t)

def make (label : String) (ts : Tokens) : Option (Nat × Mask × Tokens) := do
  let (n,t) ← sized (← take [.word "i8Array",.eq,.word "new",.word label,.lp] ts)
  let t ← take [.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "i8Array",.comma,
    .str (GeneratorMeta.ascii "length"),.comma,.lc] t
  let (m,t) ← if let some t := take [.word "value",.colon] t then do
      let (v,t) ← numberToken t
      pure (Mask.data v,t)
    else do
      let t ← take [.word "get",.lp,.rp,.lc,.word "throw"] t
      pure (Mask.poison,← take [.word "TypeError",.semi,.rc] (← tight t))
  pure (n,m,← take [.rc,.rp,.semi] t)

def iterate (name : String) (ts : Tokens) := take [.word name,.eq,.word "i8Array",.lb,
  .word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.semi] ts

def check (name : String) (n : Nat) (m : Mask) (ts : Tokens) : Option (Counter × Tokens) := do
  let (b,t) ← numberToken (← take [.word "testIterationCount",.lp,.word name,.comma] ts)
  pure (⟨n,m,b⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (n,m,t) ← make "Int8Array" (← take [.word "let"] (← countFn ts))
  let (live,t) ← check "i8Iterator" n m (← iterate "i8Iterator" (← take [.word "let"] t))
  let (n,m,t) ← make "Int8Array" t
  let (empty,t) ← check "i8Iterator" n m (← iterate "i8Iterator" t)
  let (size,mask,t) ← make "Uint8Array" t
  let (capacity,t) ← numberToken (← take [.lp,.word "new",.word "Uint8Array",.lp] t)
  let (offset,t) ← numberToken (← take [.rp,.rp,.dot,.word "set",.lp,.word "i8Array",.comma] t)
  let t ← take [.rp,.semi,.word "let",.word "g2",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi] t
  let (n,m,t) ← make "Int8Array" t
  let t ← iterate "iterator" (← take [.word "let"] t)
  let t ← take [.word "iterator",.dot,.word "next",.eq,.word "g2",.dot,.word "Array",.dot,
    .word "prototype",.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.dot,.word "next",.semi] t
  let (peer,[]) ← check "iterator" n m t | none
  pure ⟨live,empty,⟨size,mask,capacity,offset⟩,peer⟩

def approved (p : Program) := counter p.live && counter p.empty && checkCopy p.copy && counter p.peer

def Runs (p : Program) := Counted false p.live ∧ Counted false p.empty ∧
  Copied p.copy ∧ Counted true p.peer

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Runs,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,copy_iff]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨counter_iff.mp a,counter_iff.mp b,c,counter_iff.mp d⟩,
    fun ⟨a,b,c,d⟩ => ⟨⟨⟨counter_iff.mpr a,counter_iff.mpr b⟩,c⟩,counter_iff.mpr d⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedShadow
