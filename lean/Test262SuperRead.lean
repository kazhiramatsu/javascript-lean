import Test262Spread
import Test262Copy

/-! Exact class declarations, parent signatures, super argument list and
child invocation. The safe integer and record grammars remain separate,
including their distinct lexical extensions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.SuperScripts
open Values

inductive Profile where
  | items
  | record (helpers : CopyScripts.Profile)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Statement where
  | items (env : SpreadScripts.Setup) (slots : List SpreadScripts.Slot)
      (goal : SpreadScripts.Goal)
  | record (env : List CopyScripts.Setup) (entries : List CopyScripts.Entry)
      (body : List CopyScripts.Test) (bump expected : Nat)
  deriving Repr, Lean.ToExpr

def lexAll : Profile → String → Result Source.Tokens
  | .items => SpreadScripts.lexAll
  | .record _ => CopyScripts.lexAll

namespace Parser
open Assignments.Parser

private def parent : Tokens → Option Tokens
  | .word "class" :: .word "Test262ParentClass" :: .lc :: .word "constructor" ::
    .lp :: tail => some tail
  | _ => none

private def child : Tokens → Option Tokens
  | .rc :: .word "class" :: .word "Test262ChildClass" :: .word "extends" ::
    .word "Test262ParentClass" :: .lc :: .word "constructor" :: .lp :: .rp :: .lc ::
    .word "super" :: .lp :: tail => some tail
  | _ => none

private def invocation : Tokens → Option Nat
  | [.rp,.semi,.rc,.rc,.word "new",.word "Test262ChildClass",.lp,.rp,.semi,
      .word "assert",.dot,.word "sameValue",.lp,.word "callCount",.comma,
      .decimal expected,.rp,.semi] => some expected
  | _ => none

private def catches : Tokens → Option SpreadScripts.Failure
  | [.rp,.semi,.rc,.rc,.word "assert",.dot,.word "throws",.lp,.word error,.comma,
      .word "function",.lp,.rp,.lc,.word "new",.word "Test262ChildClass",.lp,
      .rp,.semi,.rc,.rp,.semi] =>
    match error with
    | "Test262Error" => some .test
    | "TypeError" => some .typeError
    | "ReferenceError" => some .reference
    | _ => none
  | _ => none

private def callback {A : Type} (test : Reader A) : Nat → Reader (List A × Nat)
  | _, .word "callCount" :: .sign false :: .gt :: .decimal bump :: .semi :: .rc :: tail =>
    some (([],bump),tail)
  | n+1, xs => do
    let (item,more) ← test xs
    let ((tests,bump),rest) ← callback test n more
    return ((item :: tests,bump),rest)
  | 0, _ => none

private def observation (env : SpreadScripts.Setup) : Reader SpreadScripts.Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs =>
    match xs with
    | .word "arguments" :: .dot :: .word "length" :: .comma :: .decimal n ::
      .rp :: .semi :: tail => some (.length n,tail)
    | .word "arguments" :: .lb :: .decimal index :: .rb :: .comma :: .decimal n ::
      .rp :: .semi :: tail => some (.index index n,tail)
    | .word "target" :: .comma :: .word "source" :: .rp :: .semi :: tail =>
      match env with
      | .source _ => some (.alias,tail)
      | _ => none
    | _ => none
  | _ => none

private def arguments (env : SpreadScripts.Setup) (xs : Tokens) :
    Option (List SpreadScripts.Slot × Tokens) := do
  let start ← child xs
  let (slots,tail) ← SpreadScripts.Parser.slots start.length start
  guard (slots.all (fun slot => (SpreadScripts.classify env slot).isSome))
  guard (slots.any (fun slot => match slot with | .atom _ => false | _ => true))
  return (slots,tail)

def items (xs : Tokens) : Option Statement := do
  let (env,rest) ← SpreadScripts.Parser.setup xs
  match rest with
  | .word "var" :: .word "callCount" :: .gt :: .decimal 0 :: .semi :: more =>
    let .rp :: .lc :: body ← parent more | none
    let ((tests,bump),after) ← callback (observation env) body.length body
    guard (!tests.isEmpty)
    let (slots,tail) ← arguments env after
    return .items env slots (.returns tests bump (← invocation tail))
  | _ =>
    let .rp :: .lc :: .rc :: after ← parent rest | none
    let (slots,tail) ← arguments env after
    return .items env slots (.raises (← catches tail))

def record (xs : Tokens) : Option Statement := do
  let (env,rest) ← CopyScripts.Parser.setup xs.length xs
  let .word "obj" :: .rp :: .lc :: body ← parent rest | none
  let ((tests,bump),after) ← callback CopyScripts.Parser.test body.length body
  guard (!tests.isEmpty)
  let start ← child after
  let (entries,tail) ← CopyScripts.Parser.entries start
  guard (entries.any (fun e => match e with | .spread _ => true | _ => false))
  return .record env entries tests bump (← invocation tail)

end Parser

def parse (profile : Profile) (ts : Source.Tokens) : Option (List Statement) := do
  let kinds := ts.map Source.Token.kind
  let stmt ← match profile with
    | .items => Parser.items kinds
    | .record _ => Parser.record kinds
  return [stmt]

def check (profile : Profile) : List Statement → Bool
  | [.items env slots goal] =>
    decide (profile = .items) && (SpreadScripts.Statement.mk env .construct slots goal).check
  | [.record env entries body bump expected] =>
    match profile with
    | .items => false
    | .record mode => (CopyScripts.Statement.mk env .construct entries body bump expected).check mode
  | _ => false

end JsProof.Test262.SuperScripts
