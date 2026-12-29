import Test262ObjectIdentityRun

/-! Object and Array may be called or constructed directly. For
String, only a string argument or an omitted argument is admitted.
This excludes user code during string conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ObjectIdentity
open DescriptorScripts.Parser (Reader Tokens)
open ReflectData (nameOK)

abbrev lexAll := SearchScripts.lexAll
abbrev intact := DescriptorScripts.contiguous

def primary : Reader Term
  | .lc :: .rc :: ts => some (.empty,ts)
  | .lb :: .rb :: ts => some (.array true,ts)
  | .word "Array" :: .lp :: .rp :: ts
  | .word "new" :: .word "Array" :: .lp :: .rp :: ts => some (.array false,ts)
  | .word "Symbol" :: .lp :: .rp :: ts => some (.symbol none,ts)
  | .word "Symbol" :: .lp :: .text d :: .rp :: ts => some (.symbol (some d),ts)
  | .word "String" :: .lp :: .rp :: ts => some (.string [],ts)
  | .word "String" :: .lp :: .text s :: .rp :: ts => some (.string s,ts)
  | .sign true :: .decimal 0 :: ts => some (.literal (.number .negZero),ts)
  | .sign false :: .decimal 0 :: ts => some (.literal (.number .posZero),ts)
  | .word "NaN" :: ts => some (.literal (.number .nan),ts)
  | ts => do
    if let some (d,rest) := ReflectAbrupt.literal ts then return (.literal d,rest)
    let .word x :: tail := ts | none
    guard (nameOK x)
    return (.name x,tail)

def argument (read : Reader Term) (construct : Bool) : Reader Term
  | .rp :: ts => some (.box construct (.literal .undef),ts)
  | ts => do
    let (a,.rp :: tail) ← read ts | none
    return (.box construct a,tail)

def term : Nat → Reader Term
  | 0,_ => none
  | n+1,.word "Object" :: .lp :: ts => argument (term n) false ts
  | n+1,.word "new" :: .word "Object" :: .lp :: ts => argument (term n) true ts
  | _+1,ts => primary ts

def expected : Reader Bool
  | .word "true" :: ts => some (true,ts)
  | .word "false" :: ts => some (false,ts)
  | _ => none

def command : Reader Statement
  | .word "var" :: .word x :: .gt :: ts => do
    guard (nameOK x)
    let (a,.semi :: rest) ← term ts.length ts | none
    return (.declare x a,rest)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "Object" :: .dot ::
    .word "is" :: .lp :: ts => do
    let (a,.comma :: rest) ← term ts.length ts | none
    let (b,.rp :: .comma :: more) ← term rest.length rest | none
    let (want,tail) ← expected more
    return (.check a b want,← ReflectData.finish tail)
  | _ => none

def reader : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (first,rest) ← command ts
    return first :: (← reader n rest)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (intact ts)
  reader ts.length (ts.map Lex.Token.kind)

theorem parsed {ts : Lex.Tokens} {p : List Statement} (ok : parse ts = some p) :
    intact ts = true ∧ reader ts.length (ts.map Lex.Token.kind) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.ObjectIdentity
