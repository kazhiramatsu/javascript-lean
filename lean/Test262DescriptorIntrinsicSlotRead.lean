import Test262DescriptorIntrinsicSlotRun

/-! Keep a single stable receiver and key across all observations.
A try/finally path requires both the success checks and the cleanup.
Descriptors must be closed data literals with explicit Booleans. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.DescriptorIntrinsicSlot
open Values (Text)
open DescriptorScripts.Parser (Tokens Reader expr)
open DescriptorScripts (Scalar localName)
open Assignments (ascii)

abbrev lexAll := SearchScripts.lexAll

def close : Tokens → Option Tokens
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

def firstDefinition : Reader (String × Text × DescriptorScripts.Expr)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word host ::
    .comma :: .text key :: .comma :: ts => do
    let (initial,.rp :: .semi :: rest) ← expr ts | none
    guard (decode initial).isSome
    return ((host,key,initial),rest)
  | _ => none

def nextDefinition (host : String) (key : Text) : Reader DescriptorScripts.Expr
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word target ::
    .comma :: ts => do
    let (.field .literal label patch,.rp :: .semi :: rest) ← expr ts | none
    guard (target == host && key == label && (decode patch).isSome)
    return (patch,rest)
  | _ => none

def snapshot (host : String) (key : Text) : Reader (String × Scalar)
  | .word "var" :: .word localId :: .gt :: .word a :: .dot ::
    .word "hasOwnProperty" :: .lp :: .text x :: .rp :: .logical .andOp ::
    .word b :: .dot :: .word y :: .gt :: .gt :: .gt :: ts => do
    guard (localName localId && localId != host && a == host && b == host &&
      key == x && key == ascii y)
    let (old,.semi :: rest) ← SearchScripts.Parser.scalar ts | none
    return ((localId,old),rest)
  | _ => none

def claims (host : String) (key : Text) (localId : String) : Tokens → Option Scalar
  | .word "assert" :: .lp :: .word x :: ts => do
    guard (x == localId)
    let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word alt :: .dot :: .word k :: .comma :: ts ← close ts | none
    guard (host == alt && key == ascii k)
    let (v,ts) ← SearchScripts.Parser.scalar ts
    guard (← close ts).isEmpty
    return v
  | _ => none

def cleanup (host : String) (key : Text) (protectedBody : Bool) : Tokens → Option Bool
  | [] => do guard (!protectedBody); return false
  | [.word "delete",.word x,.dot,.word k,.semi] => do
    guard (!protectedBody && host == x && key == ascii k)
    return true
  | [.rc,.word "finally",.lc,.word "delete",.word x,.dot,.word k,.semi,.rc] => do
    guard (protectedBody && host == x && key == ascii k)
    return true
  | _ => none

def checks (host : String) (key : Text) (initial : DescriptorScripts.Expr)
    (protectedBody : Bool) (ts : Tokens) : Option Plan := do
  if let some ((name,old),more) := snapshot host key ts then
    guard (!protectedBody)
    let (patch,more) ← nextDefinition host key more
    return .revise initial old patch (← claims host key name more)
  let (change,xs) := match nextDefinition host key ts with
    | some (e,xs) => (some e,xs)
    | none => (none,ts)
  let .word "verifyProperty" :: .lp :: .word owner :: .comma ::
    .text label :: .comma :: rest := xs | none
  guard (host == owner && key == label)
  let (expected,.rp :: .semi :: rest) ← expr rest | none
  guard (decode expected).isSome
  return .probe initial change expected (← cleanup host key protectedBody rest)

def form : Tokens → Option (String × Text × Plan)
  | .word "var" :: .word temp :: .gt :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word receiver :: .comma ::
    .text key :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" ::
    .lp :: .word x :: .comma :: .word "undefined" :: rest => do
    guard (localName temp && temp != receiver && x == temp && (← close rest).isEmpty)
    return (receiver,key,.absent)
  | xs => do
    let (inside,ts) := match xs with
      | .word "try" :: .lc :: ts => (true,ts)
      | ts => (false,ts)
    let ((host,key,initial),ts) ← firstDefinition ts
    return (host,key,← checks host key initial inside ts)

def hostName : String → Option Host
  | "JSON" => some .json
  | "Math" => some .math
  | "Function" => some .function
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (DescriptorScripts.contiguous ts)
  let (name,key,plan) ← form (ts.map Lex.Token.kind)
  let q : Job := ⟨← hostName name,key,plan⟩
  guard (available q)
  return [q]

end JsProof.Test262.DescriptorIntrinsicSlot
