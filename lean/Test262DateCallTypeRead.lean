import Test262DateCallTypeRun
import Test262ArrayLengthRestoreRead
import Test262FunctionAliasChunk

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateCallType
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (Reader take)
open ArrayLengthRestore (same natural)
open EnumerateOwnFlag (text endAssert)

abbrev lexAll := FunctionAlias.lex

def argument : Reader Arg
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.word "null",_⟩::t => some (.nil,t)
  | ⟨.word "Number",_⟩::⟨.dot,_⟩::⟨.word n,_⟩::t =>
    match n with
    | "NaN" => some (.nan,t)
    | "POSITIVE_INFINITY" => some (.positive,t)
    | "NEGATIVE_INFINITY" => some (.negative,t)
    | _ => none
  | t => do
    let (n,t) ← natural t
    return (.natural n,t)

def more : Nat → Reader (List Arg)
  | 0,_ => none
  | k+1,t => do
    let (a,t) ← argument t
    match t with
    | ⟨.rp,_⟩::t => return ([a],t)
    | ⟨.comma,_⟩::t =>
      let (args,t) ← more k t
      return (a::args,t)
    | _ => none

def arguments : Reader (List Arg)
  | ⟨.rp,_⟩::t => some ([],t)
  | t => more 10 t

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | k+1,t => do
    let (args,t) ← arguments (← take [.word "typeof",.word "Date",.lp] (← same t))
    let (s,t) ← text (← take [.comma] t)
    return ⟨args,s⟩::(← rows k (← endAssert t))

def parse (t : Tokens) : Option Program := do
  guard (!t.isEmpty)
  rows 20 t

end JsProof.Test262.DateCallType
