import Test262MathExactTrace

/-! Straight-line calls in a clean Realm. Multiplicative expressions bind
more tightly than sums and both associate to the left. Only literal
diagnostic messages are accepted. Script names are disjoint from the
intrinsics and the harness. The depth and arity caps bound the reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.MathExact
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open BoundInvocation (Reader Input)
open PrototypeGlobals (finish)

abbrev lexAll := NumberRange.lexAll

def method : String → Option Method
  | "abs" => some (.special .abs)
  | "acos" => some (.special .acos)
  | "acosh" => some (.special .acosh)
  | "asin" => some (.special .asin)
  | "asinh" => some (.special .asinh)
  | "atan" => some (.special .atan)
  | "atanh" => some (.special .atanh)
  | "cbrt" => some (.special .cbrt)
  | "cos" => some (.special .cos)
  | "cosh" => some (.special .cosh)
  | "exp" => some (.special .exp)
  | "expm1" => some (.special .expm1)
  | "log" => some (.special .log)
  | "log1p" => some (.special .log1p)
  | "sign" => some (.special .sign)
  | "sin" => some (.special .sin)
  | "sinh" => some (.special .sinh)
  | "sqrt" => some (.special .sqrt)
  | "tan" => some (.special .tan)
  | "tanh" => some (.special .tanh)
  | "log10" | "log2" => some (.special .log)
  | "ceil" => some (.integral .ceil)
  | "floor" => some (.integral .floor)
  | "round" => some (.integral .round)
  | "trunc" => some (.integral .trunc)
  | "max" => some (.extreme true)
  | "min" => some (.extreme false)
  | "fround" => some (.fround .single)
  | "f16round" => some (.fround .half)
  | "atan2" => some .atan2
  | "hypot" => some .hypot
  | "imul" => some .imul
  | "clz32" => some .clz32
  | _ => none

def localName (name : String) := BoundInvocation.identifier name

def atom : Reader Atom
  | .number n :: tail => some (.plain (.number (.ofNat n)),tail)
  | .tenths n places :: tail => some (.decimal n places,tail)
  | .str s :: tail => some (.plain (.text s),tail)
  | .word "true" :: tail => some (.plain (.flag true),tail)
  | .word "false" :: tail => some (.plain (.flag false),tail)
  | .word "null" :: tail => some (.plain .null,tail)
  | .word "undefined" :: tail => some (.plain .undef,tail)
  | .word "Infinity" :: tail => some (.plain (.number .posInfinity),tail)
  | .word "NaN" :: tail => some (.plain (.number .nan),tail)
  | .word owner :: .dot :: .word key :: tail => do
    return (.predefined (← NumberSurface.constant owner (Assignments.ascii key)),tail)
  | .word name :: tail => if localName name then some (.read name,tail) else none
  | _ => none

def args (expr : Reader Term) : Nat → Reader Arguments
  | 0,_ => none
  | _+1,.rp::tail => some (.nil,tail)
  | fuel+1,ts => do
    let (x,rest) ← expr ts
    match rest with
    | .rp::tail => some (.more x .nil,tail)
    | .comma::tail =>
      let (xs,more) ← args expr fuel tail
      return (.more x xs,more)
    | _ => none

def factor (expr : Reader Term) : Nat → Reader Term
  | 0,_ => none
  | fuel+1,.minus :: tail => do
    let (x,rest) ← factor expr fuel tail
    return (.signed true x,rest)
  | fuel+1,.plus :: tail => do
    let (x,rest) ← factor expr fuel tail
    return (.signed false x,rest)
  | _+1,.lp :: tail => do
    let (x,.rp :: rest) ← expr tail | none
    return (x,rest)
  | _+1,.word "Math" :: .dot :: .word key :: .lp :: tail => do
    let m ← method key
    let (xs,rest) ← args expr 32 tail
    return (.call m xs,rest)
  | _+1,ts => do
    let (a,rest) ← atom ts
    return (.atom a,rest)

def op : Bool → Lexeme → Option Arithmetic
  | true,.star => some .multiply
  | true,.word "/" => some .divide
  | false,.plus => some .add
  | false,.minus => some .subtract
  | _,_ => none

def chain (high : Bool) (operand : Reader Term) : Nat → Term → Reader Term
  | 0,_,_ => none
  | _+1,x,[] => some (x,[])
  | fuel+1,x,t::ts => do
    let some o := op high t | return (x,t::ts)
    let (y,rest) ← operand ts
    chain high operand fuel (.binary o x y) rest

def binary (high : Bool) (operand : Reader Term) : Reader Term := fun ts => do
  let (x,rest) ← operand ts
  chain high operand 32 x rest

def expression : Nat → Reader Term
  | 0 => fun _ => none
  | fuel+1 => binary false (binary true (factor (expression fuel) 16))

def bindLocal (declare : Bool) (name : String) (ts : Input) : Option (Statement × Input) := do
  guard (localName name)
  let (x,.semi::rest) ← expression 16 ts | none
  return (.set declare name x,rest)

def line : Reader Statement
  | .word "var" :: .word name :: .eq :: ts => bindLocal true name ts
  | .word name :: .eq :: ts => bindLocal false name ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (actual,.comma::rest) ← expression 16 ts | none
    let (expected,tail) ← expression 16 rest
    match tail with
    | [.rp] | [.comma,.str _,.rp] => some (.expect actual expected,[])
    | _ => return (.expect actual expected,← finish tail)
  | _ => none

def lines : Nat → Input → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | fuel+1,ts => do
    let (s,tail) ← line ts
    return s :: (← lines fuel tail)

def parse (ts : Tokens) := lines (ts.length+1) (NumberRange.separated ts)

end JsProof.Test262.MathExact
