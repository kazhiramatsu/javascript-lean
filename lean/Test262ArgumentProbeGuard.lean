import Test262ArgumentProbeBody

/-! Parse the caller and its exception boundary. Every sentinel
continues only on the passing branch. A call or later read that throws
also fails the group because the handler always throws. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes.Read
open Objects DescriptorScripts

open DescriptorScripts.Parser

private def rhs (saved : Saved) : Reader Expected
  | .word "Object" :: .dot :: .word "prototype" :: rest => some (.rootObject,rest)
  | rest => do
    let (v,tail) ← constant saved rest
    return (.value v,tail)

private def comparison (saved : Saved) (fn : String) (ts : Tokens) : Option ((List Scalar × Check) × Tokens) := do
  if let .word x :: .bang :: .gt :: .gt :: args := ts then
    guard (x == fn)
    let (vs,rest) ← argumentsOf fn args
    return ((vs,.same .fn),rest)
  if let .bang :: args := ts then
    let (vs,rest) ← argumentsOf fn args
    return ((vs,.truthy),rest)
  let (vs,tail) ← argumentsOf fn ts
  match tail with
  | .bang :: .gt :: .gt :: more =>
    let (v,rest) ← rhs saved more
    return ((vs,.same v),rest)
  | .dot :: more =>
    let (slot,.bang :: .gt :: .gt :: xs) ← getSlot more | none
    let (v,rest) ← rhs saved xs
    return ((vs,.field slot v),rest)
  | _ => none

private def guarded (saved : Saved) (fn : String) (op : Operation) :
    Reader (Probe × Option String)
  | .word "var" :: .word x :: .gt :: args => do
    guard (validName saved x && x != fn)
    let (vs,.semi :: tail) ← argumentsOf fn args | none
    return ((⟨op,vs,.completes⟩,some x),← catchBlock tail)
  | .word "if" :: .lp :: cond => do
    let ((vs,test),.rp :: tail) ← comparison saved fn cond | none
    return ((⟨op,vs,test⟩,none),← catchBlock (← failBlock tail))
  | _ => none

-- Each source comparison invokes the function anew, including for
-- repeated calls with the same arguments.
private def many (saved : Saved) (fn : String) (op : Operation) : Nat → Reader Program
  | 0,_ => none
  | n+1,.word "if" :: .lp :: .bang :: .lp :: args => do
    let (vs,.gt :: .gt :: .gt :: more) ← argumentsOf fn args | none
    let (v,.rp :: .rp :: tail) ← rhs saved more | none
    let (others,rest) ← many saved fn op n (← failBlock tail)
    return (⟨op,vs,.same v⟩ :: others,rest)
  | _+1,xs => some ([],xs)

private def observations (saved : Saved) (fn : String) (op : Operation) :
    Reader (Program × Option String)
  | .word "try" :: .lc :: rest => do
    let ((test,out),tail) ← guarded saved fn op rest
    return (([test],out),tail)
  | rest => do
    let (tests,tail) ← many saved fn op (rest.length+1) rest
    guard (!tests.isEmpty)
    return ((tests,none),tail)

private def start : Reader (String × Bool)
  | .word "function" :: .word name :: .lp :: .rp :: .lc :: tail => some ((name,false),tail)
  | .word "var" :: .word name :: .gt :: .word "function" :: .lp :: .rp :: .lc :: tail =>
    some ((name,true),tail)
  | _ => none

private def group (saved : Saved) (ts : Tokens) :
    Option ((String × Program × Option String) × Tokens) := do
  let ((name,expression),body) ← start ts
  guard (validName saved name)
  let (op,rest) ← operation saved body
  let tail ← match rest with
    | .semi :: xs => some xs
    | _ => if expression then none else some rest
  let ((tests,out),rest) ← observations saved name op tail
  return ((name,tests,out),rest)

private def groups (saved : Saved) (ts : Tokens) : Option Program := do
  let ((f,a,x),rest) ← group saved ts
  if rest.isEmpty then return a
  let ((g,b,y),[]) ← group saved rest | none
  guard (f != g && x != some g && y != some f)
  return a ++ b

def guardedCalls : Tokens → Option Program
  | .word "var" :: .word x :: .gt :: .text s :: .semi :: rest => do
    guard (localName x)
    groups (some (x,.constant (.text s))) rest
  | ts => groups none ts

end JsProof.Test262.ArgumentProbes.Read
