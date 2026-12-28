import Test262RegExpUnicodeLoopRun
import Test262RegExpGuardScan

/-! Consume all helper declarations before the first loop. Each body
mentions only its own parameter and literal bounds or switch labels.
Only calls to declared functions are allowed in a guard. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLoop.Parser
open Values (Text)
open TypedArrayBrands (Tokens Reader)

abbrev Functions := List (String × Test)

def reserved (fs : Functions) := ["SyntaxError","String"] ++ fs.map Prod.fst
def localName (used : List String) := RegExpIdentity.Parser.localName used

def casesOf : Nat → Reader (List Text)
  | _,.word "return" :: .word "true" :: .semi :: .word "default" :: .colon ::
      .word "return" :: .word "false" :: .semi :: .rc :: .rc :: ts => some ([],ts)
  | k+1,.word "case" :: .text s :: .colon :: ts => do
    let (rest,tail) ← casesOf k ts
    return (s :: rest,tail)
  | _,_ => none

def alternatives (param : String) : Nat → Reader (List (Text × Text))
  | k+1,.lp :: .text a :: .word "<=" :: .word left :: .logical .andOp ::
      .word right :: .word "<=" :: .text b :: .rp :: ts => do
    guard (left = param ∧ right = param)
    match ts with
    | .word "||" :: xs =>
      let (more,tail) ← alternatives param k xs
      return ((a,b) :: more,tail)
    | .semi :: .rc :: tail => return ([(a,b)],tail)
    | _ => none
  | _,_ => none

def helper (param : String) : Reader Test
  | .word "switch" :: .lp :: .word value :: .rp :: .lc :: ts => do
    guard (value = param)
    let (options,rest) ← casesOf ts.length ts
    guard (!options.isEmpty)
    return (.choices options,rest)
  | .word "return" :: ts => do
    let (bounds,rest) ← alternatives param ts.length ts
    return (.ranges bounds,rest)
  | _ => none

def functions (fs : Functions) : Nat → Reader Functions
  | k+1,.word "function" :: .word name :: .lp :: .word param :: .rp :: .lc :: ts => do
    guard (localName (reserved fs) name && localName [] param)
    let (body,rest) ← helper param ts
    functions ((name,body) :: fs) k rest
  | _,.word "function" :: _ => none
  | _,ts => some (fs,ts)

def resolve (name : String) : Functions → Option Test
  | [] => none
  | (n,p) :: fs => if name = n then some p else resolve name fs

def condition (fs : Functions) (n : String) : Reader Test
  | .bang :: .word name :: .lp :: .word id :: .rp :: ts => do
    guard (n = id)
    return (← resolve name fs,ts)
  | .word id :: .word "!==" :: .text s :: ts => do
    guard (n = id)
    return (.equal s,ts)
  | _ => none

def conjunction (fs : Functions) (n : String) : Nat → Reader (List Test)
  | 0 => fun _ => none
  | k+1 => fun ts => do
    let (p,tail) ← condition fs n ts
    if let .logical .andOp :: xs := tail then
      let (ps,rest) ← conjunction fs n k xs
      return (p :: ps,rest)
    return ([p],tail)

end JsProof.Test262.RegExpUnicodeLoop.Parser
