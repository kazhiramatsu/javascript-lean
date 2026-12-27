import Test262StringEntranceSteps

/-! Direct primitive-string calls or Function.prototype.call on a
fixed String intrinsic. One optional declaration may bind a closed
primitive or ordinary object. Conversion methods are parameterless,
cannot read this or arguments, and have no writes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringEntrance
abbrev lexAll := DataViewNumericScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open StringScripts (Argument Atom)
open BigIntMethod.Parser (blockEnd close)

def method (name : String) : Option Method := do
  match ← StringGuard.Parser.named name with
  | .normalize => some .normalize
  | .lower => some .lower
  | .upper => some .upper
  | .protocol m => some (.protocol m)
  | _ => none

def atom : Atom → Bool
  | .datum _ | .symbol none | .symbol (some (.text _)) => true
  | _ => false

def member : StringScripts.Member → Bool
  | .datum _ | .method ⟨none,.raise⟩ => true
  | .method ⟨none,.give (.atom x)⟩ => atom x
  | _ => false

def admitted : Argument → Bool
  | .simple (.atom x) => atom x
  | .name _ => true
  | .object ps => ps.all fun entry => member entry.2
  | _ => false

def argument (env : Scope) : Reader Argument := fun ts => do
  let (x,tail) ← StringScripts.Parser.argument env ts
  guard (admitted x)
  return (x,tail)

def bind : Reader (Scope × Binding)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (Realm.scriptIdentifier name)
    let (value,.semi :: tail) ← argument {} xs | none
    return (({values := [name]},some (name,value)),tail)
  | xs => some (({},none),xs)

def args (env : Scope) (m : Method) : Reader (List Argument)
  | .rp :: rest => some ([],rest)
  | xs => do
    guard (m = .normalize)
    let (x,.rp :: rest) ← argument env xs | none
    return ([x],rest)

def invocation (env : Scope) : Reader (Method × Argument × List Argument)
  | .text s :: .dot :: .word name :: .lp :: xs => do
    let m ← method name
    let (vs,rest) ← args env m xs
    return ((m,.simple (.atom (.datum (.text s))),vs),rest)
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word name ::
      .dot :: .word "call" :: .lp :: xs => do
    let m ← method name
    let (v,tail) ← argument env xs
    match tail with
    | .rp :: rest => return ((m,v,[]),rest)
    | .comma :: ys =>
      let (vs,rest) ← args env m ys
      return ((m,v,vs),rest)
    | _ => none
  | _ => none

def exception : String → Option Expected
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .harness
  | _ => none

def assertion (env : Scope) : Reader (Method × Action)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let ((m,target,vs),tail) ← invocation env xs
    return ((m,⟨target,vs,← exception error⟩),← close none (← blockEnd tail))
  | _ => none

def more (env : Scope) (m : Method) : Nat → Tokens → Option (List Action)
  | _,[] => some []
  | k+1,xs => do
    let ((actual,a),rest) ← assertion env xs
    guard (actual = m)
    return a :: (← more env m k rest)
  | 0,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((env,b),xs) ← Parser.bind (StringScripts.Parser.kinds false ts)
  let ((m,first),rest) ← Parser.assertion env xs
  return ⟨b,m,first,← Parser.more env m rest.length rest⟩

end JsProof.Test262.StringEntrance
