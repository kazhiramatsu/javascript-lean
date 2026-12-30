import Test262RegExpLegacyReceiverModel
import Test262StringLiteralScan

/-! Both receiver shapes and the dynamically constructed loop key.
A line terminator before the postfix increment is rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyReceiver
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess

abbrev Tokens := List Lex.Kind
abbrev lexAll := StringLiteralScan.lexAll

def restricted : Lex.Token → Bool
  | ⟨.question,_,true⟩ => false
  | _ => true

def beginLoop : Tokens → Option Tokens
  | .word "for" :: .lp :: .word "let" :: .word "i" :: .gt :: .decimal 1 :: .semi ::
    .word "i" :: .word "<=" :: .decimal 9 :: .semi :: .word "i" :: .question :: .rp ::
    .lc :: .word "const" :: .word "property" :: .gt :: .text [36] :: .sign false ::
    .word "i" :: .semi :: ts => some ts
  | _ => none

def expect : Tokens → Option (Bool × Tokens)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: t => do
    guard (name = "TypeError" ∨ name = "RangeError")
    return (name == "TypeError",t)
  | _ => none

def endLoop : Tokens → Bool
  | [.rc,.comma,.text x,.sign false,.word "property",.sign false,.text y,
      .rp,.semi,.rc] => decide (x.length + 2 + y.length ≤ 9007199254740991)
  | _ => false

def outside : Tokens → Option Tokens
  | .word "other" :: .dot :: .word "RegExp" :: .rp :: .semi :: t => some t
  | _ => none

def loopBody : Origin → Tokens → Option Tokens
  | .foreign,.word "Reflect" :: .dot :: .word "get" :: .lp :: .word "RegExp" ::
    .comma :: .word "property" :: .comma :: t => outside t
  | .derived,.word "MyRegExp" :: .lb :: .word "property" :: .rb :: .semi :: t => some t
  | _,_ => none

def other : Tokens → Option (Operation × Tokens)
  | .word "Reflect" :: .dot :: .word "get" :: .lp :: .word "RegExp" ::
    .comma :: .text key :: .comma :: t => do return (.get (← resolve key),← outside t)
  | .word "Reflect" :: .dot :: .word "set" :: .lp :: .word "RegExp" ::
    .comma :: .text key :: .comma :: .text v :: .comma :: t => do
    let some (.field .input b) := resolve key | none
    return (.set b v,← outside t)
  | _ => none

def member : Tokens → Option (Name × Tokens)
  | .dot :: .word k :: t => do return (← resolve ((bytes k).map Char.toNat),t)
  | .lb :: .text k :: .rb :: t => do return (← resolve k,t)
  | _ => none

def access : Origin → Tokens → Option (Operation × Tokens)
  | .foreign,t => other t
  | .derived,.word "MyRegExp" :: t => do
    let (k,rest) ← member t
    match k,rest with
    | .field .input b,.gt :: .text value :: .semi :: more => return (.set b value,more)
    | _,.semi :: more => return (.get k,more)
    | _,_ => none
  | _,_ => none

def rows (o : Origin) : Nat → Tokens → Option (List (Operation × Bool))
  | _,[] => some []
  | n+1,t => do
    let (wanted,t) ← expect t
    let (op,.rc :: .comma :: .text _ :: .rp :: .semi :: t) ← access o t | none
    return (op,wanted) :: (← rows o n t)
  | _,_ => none

def scriptBody (o : Origin) (t : Tokens) : Option Program := do
  match beginLoop t with
  | some inner =>
    let (wanted,tail) ← expect inner
    guard (endLoop (← loopBody o tail))
    return ⟨o,.loop wanted⟩
  | none =>
    let xs ← rows o t.length t
    guard (!xs.isEmpty)
    return ⟨o,.sequence xs⟩

def read : Tokens → Option Program
  | .word "const" :: .word "other" :: .gt :: .word "$262" :: .dot :: .word "createRealm" ::
    .lp :: .rp :: .dot :: .word "global" :: .semi :: t => scriptBody .foreign t
  | .word "class" :: .word "MyRegExp" :: .word "extends" :: .word "RegExp" ::
    .lc :: .rc :: t => scriptBody .derived t
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all restricted)
  read (ts.map (·.kind))

end JsProof.Test262.RegExpLegacyReceiver
