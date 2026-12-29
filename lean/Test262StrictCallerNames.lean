import Test262StrictCallerRun
import Test262FunctionGateRead

/-! The only optional semicolons after a variable initializer occur
between a right brace and a subsequent identifier with a line break.
A following left parenthesis could continue the initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StrictCaller
open BoundInvocation (Input Reader)

def lexAll := FunctionGate.lexAll

def separated : Runtime.Tokens → Bool
  | ⟨.rc,_⟩ :: ⟨.word _,false⟩ :: _ => false
  | _ :: rest => separated rest
  | [] => true

def optionalSemi : Input → Input
  | .semi :: ts => ts
  | ts => ts

def named : Reader (String × Bool)
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: ts =>
      some ((name,true),ts)
  | .word "var" :: .word name :: .eq :: .word "function" :: .lp :: .rp :: .lc :: ts =>
      some ((name,false),ts)
  | _ => none

def direct : Reader String
  | .word x :: .lp :: .rp :: .semi :: ts => some (x,ts)
  | _ => none

def invoke (name : String) : Reader Entry
  | .word "new" :: .word x :: .lp :: .rp :: .semi :: ts => do
    guard (decide (name = x))
    return (.construct,ts)
  | ts => do
    let (x,more) ← direct ts
    guard (decide (name = x))
    return (.call,more)

abbrev Chain := List Frame × String

def Chain.cons (frame : Frame) (c : Chain) : Chain := (frame :: c.1,c.2)

def nested : Nat → Reader Chain
  | 0,_ => none
  | n+1,.lp :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (inner,.rc :: .rp :: .lp :: .rp :: .semi :: rest) ← nested n ts | none
    return (Chain.cons .immediate inner,rest)
  | n+1,ts => do
    if let some ((name,declared),body) := named ts then
      let (inner,.rc :: more) ← nested n body | none
      let (method,rest) ← invoke name (optionalSemi more)
      return (Chain.cons (.named name declared method) inner,rest)
    let (x,rest) ← direct ts
    return (([],x),rest)

def assertion : Input → Option Input
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => some ts
  | _ => none

def generated (kind : Compiled) (source : Values.Text) : Option Chain := do
  guard (!source.contains 60 && !source.contains 62)
  let ts ← ForwardReceiver.inner source
  let name ← match kind,ts with
    | .built ..,[.word "return",.word x,.lp,.rp,.semi] => some x
    | .direct,[.word x,.lp,.rp,.semi]
    | .indirect _,[.word x,.lp,.rp,.semi] => some x
    | _,_ => none
  return ([.dynamic kind source],name)

def callback : Reader Chain
  | .word "var" :: .word result :: .eq :: .word "new" :: .lp :: .word "function" ::
    .lp :: .rp :: .lc :: ts => do
    let (inner,.rc :: .rp :: .semi :: tail) ← nested 8 ts | none
    return (Chain.cons (.constructed result) inner,tail)
  | .word "eval" :: .lp :: .str s :: .rp :: .semi :: ts => do
    return (← generated .direct s,ts)
  | ts => nested 8 ts

end JsProof.Test262.StrictCaller
