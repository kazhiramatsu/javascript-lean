import Test262ReflectSetterRun

/-! Postfix ++ uses the reserved SearchEffects token. Respect the
restricted line boundaries after return and before ++. Support one
ASI site between a decimal initializer and a new var declaration. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open DescriptorScripts.Parser (Reader Tokens)
open ReflectData (nameOK)
open Values (Datum)

abbrev lexAll := EntrySequence.lexAll

def restricted (ts : Lex.Tokens) := DescriptorScripts.contiguous ts &&
  ts.all (fun token => match token with
    | ⟨.question,_,true⟩ => false
    | _ => true)

def kinds : Lex.Tokens → Tokens
  | ⟨.decimal n,_,_⟩ :: ⟨.word "var",_,true⟩ :: ts =>
    .decimal n :: .semi :: .word "var" :: kinds ts
  | t::ts => t.kind :: kinds ts
  | [] => []

def initialValue : Reader Initial
  | .semi :: ts => some (.scalar .undef,ts)
  | .gt :: .lc :: .rc :: .semi :: ts => some (.ordinary none,ts)
  | .gt :: .word "Object" :: .dot :: .word "create" :: .lp :: .word x :: .rp :: .semi :: ts => do
    guard (nameOK x)
    return (.ordinary (some x),ts)
  | .gt :: ts => do
    let (d,.semi :: rest) ← ReflectAbrupt.literal ts | none
    return (.scalar d,rest)
  | _ => none

def declarations : Nat → Reader Setup
  | _,.word "var" :: .word x :: .gt :: .word "Reflect" :: ts =>
    some ([],.word "var" :: .word x :: .gt :: .word "Reflect" :: ts)
  | 0,_ => none
  | n+1,.word "var" :: .word x :: ts => do
    guard (nameOK x)
    let (d,rest) ← initialValue ts
    let (more,last) ← declarations n rest
    return ((x,d)::more,last)
  | _,ts => some ([],ts)

def params : Reader (List String)
  | .rp :: .lc :: ts => some ([],ts)
  | .word x :: .rp :: .lc :: ts => do
    guard (nameOK x)
    return ([x],ts)
  | _ => none

def effect : Reader Capture
  | .question :: .semi :: ts => some (.increment,ts)
  | .gt :: .word "arguments" :: .semi :: ts => some (.actuals,ts)
  | .gt :: .word "this" :: .semi :: ts => some (.receiver,ts)
  | _ => none

def actions : Nat → Reader (List (String × Capture) × Datum)
  | _,.rc :: ts => some (([],.undef),ts)
  | _,.word "return" :: ts => do
    let (d,.semi :: .rc :: tail) ← ReflectAbrupt.literal ts | none
    return (([],d),tail)
  | n+1,.word name :: ts => do
    guard (nameOK name)
    let (a,rest) ← effect ts
    let ((more,result),last) ← actions n rest
    return (((name,a)::more,result),last)
  | _,_ => none

def property : Reader (String × Values.Text × Setter)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
    .text k :: .comma :: .lc :: .word "set" :: .colon :: .word "function" :: .lp :: ts => do
    guard (nameOK x && DescriptorScripts.ordinaryName k)
    let (names,rest) ← params ts
    let ((cmds,d),.rc :: .rp :: .semi :: last) ← actions rest.length rest | none
    return ((x,k,⟨names,cmds,d⟩),last)
  | _ => none

end JsProof.Test262.ReflectSetter
