import Test262StringSubstrHelper

/-! Dense lists may end in a trailing comma. Elisions, accessors,
custom iterators, rebinding and arbitrary map callbacks are excluded.
The only template has three simple references in the observed order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSubstrReference.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)

def list (item : Lex.Kind → Option α) : Reader (List α)
  | .rb :: ts => some ([],ts)
  | k :: .rb :: ts => do
    let x ← item k
    return ([x],ts)
  | k :: .comma :: ts => do
    let x ← item k
    let (xs,rest) ← list item ts
    return (x :: xs,rest)
  | _ => none

def seed : Lex.Kind → Option Nat
  | .decimal n => some n
  | _ => none

def string : Lex.Kind → Option Text
  | .text xs => some xs
  | _ => none

def close : Tokens → Option Tokens
  | .comma :: .rb :: .semi :: ts | .rb :: .semi :: ts => some ts
  | _ => none

def array (used : List String) : Reader String
  | .word "const" :: .word name :: .gt :: .lb :: ts => do
    guard (fresh used name)
    return (name,ts)
  | _ => none

def mapping (used : List String) (source : String) (ts : Tokens) : Option (String × Tokens) := do
  let .word v :: .word "=>" :: tail ← eat [.word "...",.word source,.comma,.word "...",
    .word source,.dot,.word "map",.lp] ts | none
  guard (fresh used v)
  return (v,tail)

def sequence (used : List String) (ts : Tokens) : Option (List Nat × List String × Tokens) := do
  let (seeds,ts) ← array used ts
  let (ns,.semi :: ts) ← list seed ts | none
  let (signed,ts) ← array (seeds :: used) ts
  let names := signed :: seeds :: used
  let (x,ts) ← mapping names seeds ts
  let ts ← eat [.sign true,.word x,.rp] ts
  let ts ← close ts
  let (numbers,ts) ← array names ts
  let names := numbers :: names
  let (y,ts) ← mapping names signed ts
  let ts ← eat [.word y,.sign false,.fraction 5 (-1),.rp,.comma,.sign true,.word "Infinity",
    .comma,.word "Infinity",.comma,.word "NaN"] ts
  let tail ← close ts
  return (ns,names,tail)

def consume : Text → Text → Option Text
  | [],rest => some rest
  | x :: xs,y :: ys => if x == y then consume xs ys else none
  | _,_ => none

def substitute (x : String) : Text → Option (Text × Text)
  | 36 :: 123 :: xs => do
    let rest ← consume (((bytes x).map Char.toNat) ++ [125]) xs
    return ([],rest)
  | [] | 36 :: _ => none
  | c :: cs => do
    let (lit,rest) ← substitute x cs
    return (c :: lit,rest)

def message (s a b : String) (xs : Text) : Option Message := do
  let (first,xs) ← substitute s xs
  let (second,xs) ← substitute a xs
  let (third,xs) ← substitute b xs
  guard (!xs.contains 36)
  return ⟨first,second,third,xs⟩

end JsProof.Test262.StringSubstrReference.Parser
