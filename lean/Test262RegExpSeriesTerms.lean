import Test262RegExpSeriesRun

/-! A chain of early return branches keyed by a mutable exact integer
counter, or a single captured result followed by exhaustion. Field
names in this fragment are ordinary numeric keys, length and index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSeries.Parser
open Objects (Key)
open TypedArrayBrands (Reader Tokens)
open Values (Datum)
open BigIntMethod.Parser (blockEnd)
open RegExpWord.Parser (fresh)
open RegExpResult.Parser (members conversion field key)
open BoxedMethod.Parser (literal)

def fixed := ["arguments","eval"]

def allowed (k : Key) :=
  decide (k = Objects.Assign.lengthKey ∨ k = Objects.RegExpUnit.indexKey) || k.arrayIndex.isSome

def plain (ts : Tokens) : Option ((Key × Datum) × Tokens) := do
  let (k,.colon :: tail) ← key ts | none
  guard (allowed k)
  let (d,rest) ← literal tail
  return ((k,d),rest)

def result (ts : Tokens) : Option ((Key × RegExpResult.Entry) × Tokens) := do
  let ((k,.ordinary (.data v)),tail) ← field ts | none
  guard (allowed k)
  return ((k,.ordinary (.data v)),tail)

def branch (name : String) : Reader (Nat × Fields)
  | .word "if" :: .lp :: .word ref :: .equal true false :: .decimal n :: .rp ::
      .lc :: .word "return" :: .lc :: ts => do
    guard (name = ref ∧ n ≤ Objects.ArraySearch.limit)
    let (fields,tail) ← members plain [] 32 ts
    return ((n,fields),← blockEnd tail)
  | _ => none

def chain (name : String) : Nat → Reader Branches
  | 0,_ => none
  | n+1,ts => do
    let (b,tail) ← branch name ts
    match tail with
    | .word "else" :: more =>
      let (bs,rest) ← chain name n more
      return (b :: bs,rest)
    | .word "return" :: .word "null" :: more =>
      let .semi :: rest ← blockEnd more | none
      return ([b],rest)
    | _ => none

def branches (rx count : String) : Reader Plan
  | .word target :: .dot :: .word "exec" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .word localName :: .word "+=" :: .decimal 1 :: .semi :: ts => do
    guard (target = rx ∧ localName = count)
    let (bs,rest) ← chain count 24 ts
    return (.branches bs,rest)
  | _ => none

def index (used : List String) : Reader (String × StringCast.Fields)
  | .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (fresh used name)
    let (fields,.semi :: tail) ← members conversion [] 3 xs | none
    return ((name,fields),tail)
  | _ => none

def prepared (rx : String) : Option (String × StringCast.Fields) → Tokens → Option Tokens
  | none,ts => some ts
  | some (name,_),.word obj :: .dot :: .word "lastIndex" :: .gt :: .word ref :: .semi :: xs => do
    guard (obj = rx ∧ name = ref)
    return xs
  | _,_ => none

def captured (rx count : String) (pre : Option (String × StringCast.Fields)) : Reader Plan
  | .word "var" :: .word name :: .gt :: .lc :: xs => do
    guard (fresh (rx :: count :: fixed) name ∧ pre.map Prod.fst ≠ some name)
    let (fields,.semi :: .word receiver :: .dot :: .word "exec" :: .gt ::
      .word "function" :: .lp :: .rp :: .lc :: tail) ← members result [] 32 xs | none
    let .word "if" :: .lp :: .word ref :: .rp :: .lc ::
      .word "return" :: .word "null" :: ts := tail | none
    guard (receiver = rx ∧ ref = count)
    let .word set :: .gt :: .word "true" :: .semi ::
      .word "return" :: .word id :: last ← prepared rx pre (← blockEnd ts) | none
    guard (set = count ∧ id = name)
    let .semi :: rest ← blockEnd last | none
    return (.once (pre.map Prod.snd) fields,rest)
  | _ => none

end JsProof.Test262.RegExpSeries.Parser
