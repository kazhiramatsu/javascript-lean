import Test262PrototypeGuardsRun

/-! The helper receiver, the protected expression and the later
observation must refer to the same pristine constructor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.PrototypeGuards
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | ⟨.word "throw",_⟩ :: ⟨_,true⟩ :: _
  | ⟨.word "return",_⟩ :: ⟨_,true⟩ :: _
  | _ :: ⟨.increment,true⟩ :: _ => false
  | _ :: rest => lines rest
  | [] => true

def consume : Input → Input → Option Input
  | [],tail => some tail
  | x::xs,y::ys => do
    guard (decide (x = y))
    consume xs ys
  | _,_ => none

def owner : String → Option Owner
  | "Object" => some .object
  | "Function" => some .function
  | _ => none

def bool : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def field (k : Values.Text) : Option Metadata := do
  if k == Assignments.ascii "name" then return .name
  guard (k == Assignments.ascii "length")
  return .length

def details : Input → Option Fields
  | .lc :: .word "value" :: .colon :: xs => do
    let (v,.comma :: .word "writable" :: .colon :: .word w :: .comma ::
      .word "enumerable" :: .colon :: .word e :: .comma ::
      .word "configurable" :: .colon :: .word c :: rest) ← BoundInvocation.scalar xs | none
    match rest with
    | [.rc,.rp,.semi] | [.comma,.rc,.rp,.semi] => return ⟨v,← bool w,← bool e,← bool c⟩
    | _ => none
  | _ => none

def caught : Reader String
  | .rc :: .word "catch" :: .lp :: .word x :: .rp :: .lc :: ts => do
    guard (BoundInvocation.identifier x)
    let rest ← consume [.word "if",.lp,.word x,.word "instanceof",.word "Test262Error",
      .rp,.lc,.word "throw",.word x,.semi,.rc] ts
    return (x,rest)
  | _ => none

def raised (name : String) (ts : Input) : Option Wanted := do
  let .str _ :: .rp :: .semi :: tail ← consume [.word name,.dot,.word "prototype",
    .lp,.rp,.semi,.word "throw",.word "new",.word "Test262Error",.lp] ts | none
  let (_,[.rc]) ← caught tail | none
  return .throws

def returned (name : String) (ts : Input) : Option Wanted := do
  let args ← consume [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,
    .word "prototype",.lp,.rp,.comma] ts
  let (expected,tail) ← BoundInvocation.scalar args
  let [.rc,.word "catch",.lp,.word x,.rp,.lc,.word "throw",.word "new",
    .word "Test262Error",.lp,.str _,.plus,.word y,.rp,.semi,.rc] ←
    PrototypeGlobals.finish tail | none
  guard (BoundInvocation.identifier x && x == y)
  return .value expected

def readonly (alias ctor : String) (ts : Input) : Option Program := do
  guard (BoundInvocation.identifier alias)
  let start ← consume [.word "verifyNotWritable",.lp,.word ctor,.comma,
    .str (Assignments.ascii "prototype"),.comma,.word "null",.comma,.word "function",.lp,
    .rp,.lc,.word "return"] ts
  let (_,tail) ← BoundInvocation.scalar start
  let compared ← consume [.semi,.rc,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word ctor,.dot,.word "prototype",.comma,.word alias] tail
  let .word "try" :: .lc :: body ← PrototypeGlobals.finish compared | none
  return .readonly (← owner ctor) (← returned ctor body <|> raised ctor body)

end JsProof.Test262.PrototypeGuards
