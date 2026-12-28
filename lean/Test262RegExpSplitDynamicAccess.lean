import Test262RegExpSplitDynamicBody

/-! One optional setter and one following getter can share the cursor
property. Restrict the setter's parameter to a fresh name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpSplitDynamic.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
open RegExpWord.Parser (fresh)
open RegExpClosures.Parser (raises)

def log (s : Scope) (arg : String) (save : Option String) : Reader Setter
  | .rc :: xs => some (.store save none,xs)
  | .word name :: .word "+=" :: .word id :: .sign false :: .text text :: xs => do
    guard (id = arg ∧ save ≠ some name ∧ s.variables.contains name)
    return (.store save (some (name,text)),← blockEnd xs)
  | _ => none

def setter (s : Scope) (arg : String) : Reader Setter
  | .word "throw" :: xs => do return (.raise,← raises (.word "throw" :: xs))
  | .word name :: .gt :: .word ref :: .semi :: xs => do
    guard (arg = ref ∧ s.variables.contains name)
    log s arg (some name) xs
  | xs => log s arg none xs

def getter (s : Scope) : Reader Getter
  | .word "return" :: xs => do
    let (e,tail) ← expr s xs
    return (.read e,← blockEnd tail)
  | xs => do return (.raise,← raises xs)

def cursor (s : Scope) : Reader (Option Setter × Option Getter)
  | .word "set" :: .word "lastIndex" :: .lp :: .word arg :: .rp :: .lc :: xs => do
    guard (fresh s.used arg)
    let (store,.comma :: xs) ← setter s arg xs | none
    match xs with
    | .word "get" :: .word "lastIndex" :: .lp :: .rp :: .lc :: tail =>
      let (read,.comma :: rest) ← getter s tail | none
      return ((some store,some read),rest)
    | _ => return ((some store,none),xs)
  | xs => some ((none,none),xs)

def machine (s : Scope) (owner : Option String) (ts : Tokens) : Option (Machine × Tokens) := do
  let ((set,get),.word "exec" :: .colon :: xs) ← cursor s ts | none
  let (b,.rc :: tail) ← execBody s owner xs | none
  return (⟨set,get,b⟩,tail)

end JsProof.Test262.RegExpSplitDynamic.Parser
