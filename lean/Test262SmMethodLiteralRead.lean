import Test262SmMethodLiteralKeys

/-!
Every admitted token is consumed. Distinguish actual directives from cooked-equivalent literals. Preserve the assigned and predicted values separately, the generated source fragments, and both loop counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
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

structure GeneratedCheck where
  size : Nat
  expected : Text
  finalExpected : Text
  deriving Lean.ToExpr

def header (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.word "for",.lp,.word "i",.eq,.number 0,.semi,.word "i",
    SmStrictRebind.less] t)
  guard (0 < n ∧ n ≤ Arrays.maxLength)
  let t ← tight (← take [.semi,.word "i"] t)
  pure (n,← take [.increment,.rp] t)

def dynamic (t : Tokens) : Option (GeneratedCheck × Tokens) := do
  let (n,t) ← header (← take [.word "var",.word "code",.eq,.str Generated.literalStart,.semi] t)
  let t ← finish (← take [.word "code",.addEq,.str Generated.left,.plus,.word "i",.plus,
    .str Generated.right] t)
  let t ← take [.word "code",.addEq,.str Generated.tail,.semi,.word "var",.word "obj",.eq,
    .word "eval",.lp,.word "code",.rp,.semi] t
  let (m,t) ← header t
  guard (n = m)
  let (expected,t) ← textToken (← take [.word "obj",.lb,.str Generated.stem,.plus,.word "i",
    .rb,.lp,.rp,.comma] (← same t))
  let (last,t) ← textToken (← take [.word "obj",.lb,.str (ascii "bar"),.rb,.lp,.rp,.comma]
    (← same (← endCheck t)))
  pure (⟨n,expected,last⟩,← endCheck t)

def invokeObject (t : Tokens) : Option (Slice × Tokens) := do
  let (v,t) ← literal (← take [.word "var",.word "obj",.eq,.lc,.word "a",.colon] t)
  let t ← tight (← take [.comma,.word "meth",.lp,.rp,.lc,.word "return"] t)
  let t ← finish (← take [.word "this",.dot,.word "a",.semi,.rc,.rc] t)
  let (q1,t) ← test "obj" "meth" (.invoke [] none) t
  let t ← take [.word "var",.word "obj2",.eq,.word "Object",.dot,.word "create",
    .lp,.word "obj",.rp,.semi] t
  let (q2,t) ← expectation .other (key "meth") (.invoke [] none)
    (← take [.word "obj2",.dot,.word "meth",.lp,.rp] (← same t))
  pure ([.define (key "a") (.value v),define "meth" .self,q1,.inherit,q2],t)

def callObject (t : Tokens) : Option (Slice × Tokens) := do
  let (x,t) ← returns (← take [.word "var",.word "obj",.eq,.lc,.word "a"] t)
  let t ← finish (← take [.rc] t)
  let (q,t) ← expectation (.target (key "a")) (key "call") .via
    (← take [.word "obj",.dot,.word "a",.dot,.word "call",.lp,.rp] (← same t))
  pure ([define "a" (.constant x),q],t)

def triple (dataFirst : Bool) (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "meth"] t
  let (x,t) ← if dataFirst then do
      let (n,t) ← number (← take [.colon] t)
      pure (Command.define (key "meth") (.value (num n)),t)
    else do
      let (v,t) ← returns t
      pure (define "meth" (.constant v),t)
  let (y,t) ← returns (← take [.comma,.word "meth"] t)
  let t ← take [.comma,.word "meth"] t
  let (z,t) ← if dataFirst then do
      let (v,t) ← returns t
      pure (define "meth" (.constant v),t)
    else do
      let (n,t) ← number (← take [.colon] t)
      pure (Command.define (key "meth") (.value (num n)),t)
  let (q,t) ← test "obj" "meth" (if dataFirst then .invoke [] none else .read)
    (← finish (← take [.rc] t))
  let t ← if dataFirst then pure t else
    take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.word "function",.lp,.rp,.lc,.word "obj",.dot,.word "meth",
    .lp,.rp,.semi,.rc,.rp,.semi] t
  pure ([x,define "meth" (.constant y),z,q],t)

def strictCall (computedName : Bool) (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "a",.eq,.lc] t
  let t ← take (if computedName then [.lb,.str (ascii "b"),.rb] else [.word "b"]) t
  let t ← tight (← take [.lp,.word "c",.rp,.lc,SmGeneratorSyntax.directive,.semi,
      .word "return"] t)
  let t ← take [.word "c",.semi,.rc,.rc,.semi] t
  let (v,t) ← literal (← take [.word "a",.dot,.word "b",.lp] (← same t))
  let (q,t) ← expectation .here (key "b") (.invoke [v] none) (← take [.rp] t)
  pure ([define "b" .identity,q],t)

def reserved (name : String) (t : Tokens) : Option (List Slice × Tokens) := do
  let (v,t) ← returns (← take [.word name,.eq,.lc,.word "static"] t)
  let (q,t) ← test name "static" (.invoke [] none) (← finish (← take [.rc] t))
  let (g,t) ← returns (← take [.word name,.eq,.lc,.word "get",.word "static"] t)
  let (r,t) ← test name "static" .read (← finish (← take [.rc] t))
  let t ← take [.word name,.eq,.lc,.word "set",.word "static",.lp,.word "x",.rp,.lc] t
  let (w,t) ← literal (← take [.word "x",.comma] (← same t))
  let t ← take [.rc,.rc,.semi,.word name,.dot,.word "static",.eq] (← endCheck t)
  let (x,t) ← literal t
  pure ([[define "static" (.constant v),q],[define "static" (.constant g) .getter,r],
    [define "static" (.expect w) .setter,.assign (key "static") x]],← finish t)

def closing (t : Tokens) : Option (Slice × Slice × Tokens) := do
  let (q,t) ← expectation (.target (key "method")) (key "name") .read
    (← take [.lp,.lc,.word "method",.lp,.rp,.lc,.rc,.rc,.rp,.dot,.word "method",
      .dot,.word "name"] (← same t))
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.lp,.lc,.word "method",.lp,.rp,.lc,.word "method",
    .lp,.rp] t
  let t ← finish (← take [.rc,.rc,.rp,.dot,.word "method",.lp,.rp] (← finish t))
  pure ([define "method" .empty,q],[define "method" .unbound],← take [.rc,.rp,.semi] t)

structure Program where
  before : List Text
  rows : List Slice
  afterArgs : List Text
  keys : List Slice
  generated : GeneratedCheck
  calls : List Slice
  duplicate : Slice
  strictCalls : List Slice
  reference : Slice
  deriving Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let (bad,t) ← SmMethodGrammar.series 17 (← SmMethodGrammar.helper t)
  let (args,t) ← argCases 9 (← take [.word "var",.word "b",.semi] t)
  let (bad2,t) ← SmMethodGrammar.series 10 t
  let (m,t) ← mix t
  let (c,t) ← computed t
  let (s,t) ← symbols t
  let (d,t) ← metadata t
  let (g,t) ← dynamic t
  let (i,t) ← invokeObject t
  let (j,t) ← callObject t
  let (k,t) ← triple true t
  let (l,t) ← triple false t
  let (a,t) ← strictCall false t
  let (b,t) ← strictCall true t
  let (x,t) ← reserved "a" t
  let (y,t) ← reserved "obj" (← take [.word "function",.word "testStrictMode",.lp,
    .rp,.lc,SmGeneratorSyntax.directive,.semi,.word "var"] t)
  let (e,f,[]) ← closing (← take [.rc,.word "testStrictMode",.lp,.rp,.semi] t) | none
  pure ⟨bad,args,bad2,[m,c,s,d],g,[i,j,k],l,a::b::(x ++ y ++ [e]),f⟩

end JsProof.Test262.SmMethodLiteral
