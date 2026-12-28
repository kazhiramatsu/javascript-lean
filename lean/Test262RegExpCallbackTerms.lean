import Test262RegExpCallbackRun

/-! A closed callback either returns a fresh object with literal
conversion methods, returns a literal or a formal, or throws. Parameter
names are distinct and their position in the declaration determines
the selected argument. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpCallback.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (blockEnd)
open RegExpResult.Parser (method members)

def member (ts : Tokens) : Option ((Objects.Key × StringScripts.Member) × Tokens) := do
  let (k,tail) ← StringCast.Parser.key ts
  guard (k = Objects.Conversion.toStringKey ∨ k = Objects.Conversion.valueOfKey)
  let (m,rest) ← method tail
  let x : StringScripts.Exit ← match m.exit with
    | .value d => some (.give (.atom (.datum d)))
    | .error => some .raise
    | _ => none
  return ((k,.method ⟨none,x⟩),rest)

def fixed := ["eval","arguments","undefined","NaN","Infinity","Test262Error","TypeError","Symbol"]

def args (used : List String) : Nat → Reader (List String)
  | _,.rp :: xs => some ([],xs)
  | n+1,.word name :: xs => do
    guard (fresh used name)
    match xs with
    | .rp :: rest => return ([name],rest)
    | .comma :: more =>
      let (names,rest) ← args (name :: used) n more
      return (name :: names,rest)
    | _ => none
  | _,_ => none

def result (names : List String) : Reader Body
  | .lc :: xs => do
    let (fields,rest) ← members member [] 2 xs
    return (.create fields,rest)
  | .word id :: xs => do
    if names.contains id then return (.formal (names.idxOf id),xs)
    let (d,rest) ← BoxedMethod.Parser.literal (.word id :: xs)
    return (.constant d,rest)
  | ts => do
    let (d,rest) ← BoxedMethod.Parser.literal ts
    return (.constant d,rest)

def body (used : List String) : Reader Body
  | .lp :: xs => do
    let (names,.lc :: tail) ← args used 32 xs | none
    if let .word "return" :: more := tail then
      let (e,rest) ← result names more
      return (e,← blockEnd rest)
    return (.halt,← RegExpMatchError.Parser.raiseBody (.lp :: .rp :: .lc :: tail))
  | _ => none

def declaration (used : List String) : Reader (String × Body)
  | .word "var" :: .word name :: .gt :: .word "function" :: xs => do
    guard (fresh (fixed ++ used) name)
    let (b,.semi :: tail) ← body (name :: fixed ++ used) xs | none
    return ((name,b),tail)
  | _ => none

end JsProof.Test262.RegExpCallback.Parser
