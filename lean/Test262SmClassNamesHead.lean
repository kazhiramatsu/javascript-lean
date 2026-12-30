import Test262SmClassNamesDynamic

/-!
Read both throwing callbacks, the four computed and ordinary property combinations, three ordered prefix increments and the materialized descriptor. The expected values and tested object keys come from separate productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open SmMethodLiteral (test desc)

def regex := Lexeme.word "#literal:x"
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '/', 'x'::'/'::more => some (.symbol regex,more)
  | _,_ => SmStrictRebind.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
abbrev lex := SmScanner.lex scheme

def assertion (name : String) := take [.word "assert",.dot,.word "throws",.lp,.word name,
  .comma,.word "function",.lp,.rp,.lc]
def returnFrom := take [.rc,.rp,.semi]

def unbound (write : Bool) (t : Tokens) : Option Tokens := do
  let t ← assertion "ReferenceError" t
  let t ← if write then take [.word "field1",.eq,.number 1,.semi] t else some t
  returnFrom (← take [.word "var",.word "a",.eq,.lc,.lb,.word "field1",.rb,.colon,
    .str (ascii "a"),.comma,.lb,.word "field2",.rb,.colon,.str (ascii "b"),.rc,.semi] t)

def begin := take [.word "var",.word "a",.eq,.lc]

def checkIndex (n : Nat) (t : Tokens) := do
  expectation .here (Assign.indexKey n) .read
    (← take [.word "a",.lb,.number n,.rb] (← same t))

def twoFields (quoted computed : Bool) (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.lb,if quoted then .str (ascii "f1") else .word "f1",.rb,.colon] (← begin t)
  let (a,t) ← textToken t
  let t ← take [.comma] t
  let t ← if computed then do
    let t ← take [.lb] t
    let t ← if quoted then take [.increment] t else some t
    take [.word "f2",.rb] t
  else take [.word "f2"] t
  let (b,t) ← textToken (← take [.colon] t)
  let t ← take [.rc,.semi] t
  let (r,t) ← if quoted then test "a" "f1" .read t else checkIndex 1 t
  let n := if quoted then 3 else 2
  let (s,t) ← if computed then checkIndex n t else test "a" "f2" .read t
  let x := if quoted then key "f1" else Assign.indexKey 1
  let y := if computed then Assign.indexKey n else key "f2"
  pure ([.define x (.value (.primitive (.text a))),.define y (.value (.primitive (.text b))),r,s],t)

def increment := take [.lb,.str stem,.plus,.increment,.word "i",.rb,.colon,.word "i"]

def consecutive (t : Tokens) : Option (Slice × Tokens) := do
  let t ← increment (← begin (← take [.word "var",.word "i",.eq,.number 0,.semi] t))
  let t ← increment (← take [.comma] t)
  let t ← increment (← take [.comma] t)
  let (a,t) ← test "a" "foo1" .read (← take [.rc,.semi] t)
  let (b,t) ← test "a" "foo2" .read t
  let (c,t) ← test "a" "foo3" .read t
  pure ([.define (name 1) (.value (num 1)),.define (name 2) (.value (num 2)),
    .define (name 3) (.value (num 3)),a,b,c],t)

def descriptor (t : Tokens) : Option (Slice × Tokens) := do
  let (v,t) ← number (← take [.word "a",.eq,.lc,.lb,.str (ascii "b"),.rb,.colon] t)
  let t ← take [.rc,.semi,.word "var",.word "b",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "a",.comma,.str (ascii "b"),.rp,.semi] t
  let (w,t) ← desc "configurable" t
  let (x,t) ← desc "enumerable" t
  let (y,t) ← desc "writable" t
  let (z,t) ← desc "value" t
  pure ([.define (key "b") (.value (num v)),.descriptor (key "b"),w,x,y,z],t)

structure Head where
  early : List Slice
  first : List Text
  json : Text
  shape : Slice
  deriving Lean.ToExpr

def decodeHead (ts : Tokens) : Option (Head × Tokens) := do
  let t ← unbound true (← unbound false (← SmMethodGrammar.helper ts))
  let t ← take [.word "var",.word "f1",.eq,.number 1,.semi,.word "var",.word "f2",
    .eq,.number 2,.semi] t
  let (a,t) ← twoFields false true t
  let (b,t) ← twoFields false false t
  let (c,t) ← twoFields true true t
  let (d,t) ← twoFields true false t
  let (e,t) ← consecutive t
  let (xs,t) ← SmMethodGrammar.series 14 (← take [.word "var",.word "expr",.eq,
    .str (ascii "abc"),.semi] t)
  let (j,t) ← textToken (← take [.word "JSON",.dot,.word "parse",.lp] (← assertion "SyntaxError" t))
  let (f,t) ← descriptor (← returnFrom (← take [.rp,.semi] t))
  pure (⟨[a,b,c,d,e],xs,j,f⟩,t)

end JsProof.Test262.SmClassNames
