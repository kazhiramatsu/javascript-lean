import Test262RegExpCopyRun

/-! Omitted and explicit undefined primitive patterns normalize to
the same empty string. A string-valued override is distinct from an
omitted second argument even if it is the empty string. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCopy.Parser
open Values (Text)
open RegExpModifier (Source compile spelling)
open TypedArrayBrands (Reader Tokens)

def options : Reader (Option Text)
  | .comma :: .text f :: .rp :: tail => some (some f,tail)
  | .comma :: .word "undefined" :: .rp :: tail
  | .comma :: .word "void" :: .decimal 0 :: .rp :: tail
  | .rp :: tail => some (none,tail)
  | _ => none

def pattern : Reader Text
  | .word "undefined" :: ts | .word "void" :: .decimal 0 :: ts => some ([],ts)
  | .text s :: ts => some (s,ts)
  | .rp :: ts => some ([],.rp :: ts)
  | _ => none

def primitive (ts : Tokens) : Option (Source × Tokens) := do
  let (s,ts) ← pattern ts
  let (f,tail) ← options ts
  return (⟨⟨s,f⟩,true⟩,tail)

def raw : Reader Source
  | .word "new" :: .word "RegExp" :: .lp :: ts | .word "RegExp" :: .lp :: ts => primitive ts
  | .word "new" :: .word "RegExp" :: ts => some (⟨⟨[],none⟩,true⟩,ts)
  | .word x :: ts => do return (⟨← spelling x,false⟩,ts)
  | _ => none

def origin (ts : Tokens) : Option (Source × Tokens) := do
  let (s,ts) ← raw ts
  guard (compile s.x).isSome
  return (s,ts)

def target (s : Source) (ts : Tokens) : Option (Request × Tokens) := do
  let (flags,xs) ← options ts
  let x := Request.mk s flags
  guard (compile x.copy.x).isSome
  return (x,xs)

def anonymous : Reader Request
  | .word "new" :: .word "RegExp" :: .lp :: ts => do
    let (s,ts) ← origin ts
    target s ts
  | _ => none

end JsProof.Test262.RegExpCopy.Parser
