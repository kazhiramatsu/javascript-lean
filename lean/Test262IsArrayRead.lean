import Test262ArrayRead

/-! Closed scripts for Array.isArray. Ordinary object literals may have
numeric fields and length. Function creation, an arguments capture,
construction under a selected prototype, and revocable or nested proxies
are represented explicitly. Intrinsic bindings cannot be redeclared. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.IsArrayScripts
open Objects Values

inductive Other where
  | date | regexp | syntaxError | function | math | json | global
  deriving Repr, Lean.ToExpr

inductive Input where
  | base (b : ArrayScripts.Base)
  | object (fields : List (Key × ArrayScripts.Constant))
  | other (kind : Other)
  | variableRef (name : String)
  | handleProxy
  | child
  deriving Repr, Lean.ToExpr

inductive Handler where
  | empty
  | throwing (name : String)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | store (id : String) (arg : Input)
  | capture (args : List ArrayScripts.Constant)
  | alias
  | setPrototype
  | proxy (id : String) (target : Input) (handler : Handler)
  | revocable (target : Input) (handler : Handler)
  | revoke
  | same (arg : Input) (answer : Bool)
  | throws (arg : Input)
  | arity (n : Nat)
  | kind (s : Text)
  deriving Repr, Lean.ToExpr

abbrev lexAll := ArrayScripts.lexAll

namespace Parser
open Assignments.Parser

private def field : Reader (Key × ArrayScripts.Constant)
  | .word "length" :: .colon :: tail => do
    let (v,rest) ← ArrayScripts.Parser.constant tail
    return ((Assign.lengthKey,v),rest)
  | .decimal n :: .colon :: tail => do
    guard (n ≤ 2^53)
    let (v,rest) ← ArrayScripts.Parser.constant tail
    return ((Assign.indexKey n,v),rest)
  | _ => none

private def fields : Nat → Reader (List (Key × ArrayScripts.Constant))
  | _, .rc :: tail => some ([],tail)
  | n+1, ts => do
    let (p,rest) ← field ts
    match rest with
    | .rc :: tail => return ([p],tail)
    | .comma :: xs => do
      let (ps,tail) ← fields n xs
      return (p :: ps,tail)
    | _ => none
  | _, _ => none

private def variables (name : String) : Bool :=
  ["proto","Con","child","objectProxy","arrayProxy","arrayProxyProxy","source","outer"].contains name

private def input : Reader Input
  | .lc :: ts => do
    let (ps,tail) ← fields ts.length ts
    guard ((ps.map Prod.fst).eraseDups.length = ps.length)
    return (.object ps,tail)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: tail => some (.other .function,tail)
  | .word "new" :: .word "Date" :: .lp :: .decimal 0 :: .rp :: tail => some (.other .date,tail)
  | .word "new" :: .word "RegExp" :: .lp :: .rp :: tail => some (.other .regexp,tail)
  | .word "new" :: .word "SyntaxError" :: .lp :: .rp :: tail => some (.other .syntaxError,tail)
  | .word "new" :: .word "Con" :: .lp :: .rp :: tail => some (.child,tail)
  | .word "Math" :: tail => some (.other .math,tail)
  | .word "JSON" :: tail => some (.other .json,tail)
  | .word "this" :: tail => some (.other .global,tail)
  | .word "handle" :: .dot :: .word "proxy" :: tail => some (.handleProxy,tail)
  | ts => do
    if let .word name :: rest := ts then
      if variables name || name == "arg" || name == "f" then return (.variableRef name,rest)
    let (b,tail) ← ArrayScripts.Parser.base ts
    return (.base b,tail)

private def handler : Reader Handler
  | .lc :: .rc :: rest => some (.empty,rest)
  | .lc :: .word name :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp ::
      .semi :: .rc :: .rc :: rest => do
    guard (["get","getPrototypeOf","has","getOwnPropertyDescriptor","ownKeys"].contains name)
    return (.throwing name,rest)
  | _ => none

private def makeProxy : Reader (Input × Handler)
  | ts => do
    let (target,.comma :: rest) ← input ts | none
    let (h,.rp :: .semi :: tail) ← handler rest | none
    return ((target,h),tail)

private def call : Reader Input
  | .word "Array" :: .dot :: .word "isArray" :: .lp :: ts => do
    let (arg,.rp :: tail) ← input ts | none
    return (arg,tail)
  | _ => none

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .word "sameValue" :: .lp :: .word "Array" :: .dot :: .word "isArray" ::
      .dot :: .word "length" :: .comma :: .decimal n :: xs => do
    guard (n ≤ 2^53)
    return (.arity n,← endAssertion xs)
  | .word "sameValue" :: .lp :: .word "typeof" :: .word "f" :: .comma :: .text s :: xs => do
    return (.kind s,← endAssertion xs)
  | .word "sameValue" :: .lp :: ts => do
    let (arg,.comma :: .word b :: rest) ← call ts | none
    guard (b = "true" ∨ b = "false")
    return (.same arg (b == "true"),← endAssertion rest)
  | .word "throws" :: .lp :: .word "TypeError" :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: ts => do
    let (arg,.semi :: .rc :: more) ← call ts | none
    return (.throws arg,← endAssertion more)
  | _ => none

private def arguments : Nat → Reader (List ArrayScripts.Constant)
  | _, .rp :: tail => some ([],tail)
  | n+1, ts => do
    let (v,rest) ← ArrayScripts.Parser.constant ts
    match rest with
    | .rp :: tail => return ([v],tail)
    | .comma :: more => do
      let (vs,tail) ← arguments n more
      return (v :: vs,tail)
    | _ => none
  | _, _ => none

private def statement : Reader Statement
  | .word "assert" :: .dot :: ts => assertion ts
  | .word "var" :: .word "arg" :: .semi :: .lp :: .word "function" :: .word "fun" ::
      .lp :: .rp :: .lc :: .word "arg" :: .gt :: .word "arguments" :: .semi :: .rc :: .lp :: ts => do
    let (args,.rp :: .semi :: rest) ← arguments ts.length ts | none
    guard (args.length ≤ Arrays.maxLength)
    return (.capture args,rest)
  | .word "var" :: .word "f" :: .gt :: .word "Array" :: .dot :: .word "isArray" ::
      .semi :: ts => some (.alias,ts)
  | .word "Con" :: .dot :: .word "prototype" :: .gt :: .word "proto" :: .semi :: ts =>
    some (.setPrototype,ts)
  | .word "var" :: .word "handle" :: .gt :: .word "Proxy" :: .dot :: .word "revocable" ::
      .lp :: ts => do
    let ((target,h),tail) ← makeProxy ts
    return (.revocable target h,tail)
  | .word "handle" :: .dot :: .word "revoke" :: .lp :: .rp :: .semi :: tail =>
    some (.revoke,tail)
  | .word "var" :: .word id :: .gt :: .word "new" :: .word "Proxy" :: .lp :: ts => do
    guard (variables id && id != "Con")
    let ((target,h),tail) ← makeProxy ts
    return (.proxy id target h,tail)
  | .word "var" :: .word id :: .gt :: ts => do
    guard (variables id)
    let (x,.semi :: tail) ← input ts | none
    if id = "Con" then
      let .other .function := x | none
    return (.store id x,tail)
  | _ => none

def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (s,tail) ← statement ts
    return s :: (← statements n tail)

end Parser

def parse (ts : Source.Tokens) : Option (List Statement) :=
  Parser.statements ts.length (ts.map Source.Token.kind)

end JsProof.Test262.IsArrayScripts
