import Test262WrapperEdits

/-! Each expression contains one fresh wrapper. The contexts determine
the conversion hint and continuation. Diagnostic messages are read as
optional literal arguments to the assertion functions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.Wrappers.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntConversion.Parser (literal big)
open BigIntMethod.Parser (close blockEnd)

def constant : Reader Symbols.Constant
  | .word "Symbol" :: .dot :: .word name :: xs => do
    let c ← Symbols.lookup name
    guard (c.name = name)
    return (c,xs)
  | _ => none

def primitive : Reader Subject
  | .word "Symbol" :: .lp :: .rp :: xs => some (.fresh none,xs)
  | .word "Symbol" :: .lp :: .text v :: .rp :: xs => some (.fresh (some v),xs)
  | xs => do
    if let some (c,tail) := constant xs then return (.constant c,tail)
    let (z,tail) ← big xs
    return (.bigint z,tail)

def wrapper : Reader Subject
  | .word "Object" :: .lp :: xs => do
    let (x,.rp :: tail) ← primitive xs | none
    return (x,tail)
  | _ => none

def comparable : Reader Objects.Value := fun xs => do
  if let some (c,tail) := constant xs then return (.symbol c.id,tail)
  let (v,tail) ← literal xs
  match v with
  | .big _ | .text _ | .number _ => return (.primitive v,tail)
  | _ => none

def fields : Nat → Table → Reader Table
  | 0,_,_ => none
  | n+1,rev,.text key :: .colon :: xs => do
    guard (key ≠ Assignments.ascii "__proto__" ∧ !rev.any (fun row => row.1 == key))
    let (v,tail) ← literal xs
    let next := (key,v) :: rev
    match tail with
    | .rc :: more => return (next.reverse,more)
    | .comma :: more => fields n next more
    | _ => none
  | _,_,_ => none

def right : Reader Use
  | .equal false neg :: xs => do
    let (rhs,tail) ← comparable xs
    return (.loose rhs neg,tail)
  | .word "<=" :: .text t :: xs => some (.lessEqualText t,xs)
  | .sign true :: .decimal 0 :: xs => some (.minusZero,xs)
  | .word "/" :: .decimal 0 :: xs => some (.divideZero,xs)
  | .word "*" :: .decimal 1 :: xs => some (.timesOne,xs)
  | .word "*" :: xs => do
    let (z,tail) ← big xs
    return (.timesBig z,tail)
  | .sign false :: xs => do
    let (z,tail) ← big xs
    return (.plusBig z,tail)
  | _ => none

def brace (use : Use) (xs : Tokens) : Option ((Subject × Use) × Tokens) := do
  let (x,.rp :: rest) ← wrapper xs | none
  return ((x,use),rest)

def expression : Reader (Subject × Use)
  | .text s :: .sign false :: xs => do
    let (x,tail) ← wrapper xs
    return ((x,.concatenate s),tail)
  | .decimal 1 :: .sign false :: xs => do
    let (x,tail) ← wrapper xs
    return ((x,.onePlus),tail)
  | .sign false :: xs => do
    let (x,tail) ← wrapper xs
    return ((x,.unaryPlus),tail)
  | .word "Number" :: .lp :: xs => brace .asNumber xs
  | .word "String" :: .lp :: xs => brace .asText xs
  | .text [] :: .dot :: .word "concat" :: .lp :: xs => brace .asText xs
  | .word "new" :: .word "Date" :: .lp :: xs => do
    let (x,.rp :: tail) ← wrapper xs | none
    if let .dot :: .word "getTime" :: .lp :: .rp :: rest := tail then
      return ((x,.date true),rest)
    return ((x,.date false),tail)
  | .lc :: xs => do
    let (table,.lb :: rest) ← fields xs.length [] xs | none
    let (x,.rb :: tail) ← wrapper rest | none
    return ((x,.index table),tail)
  | .word "Object" :: xs => do
    let (x,tail) ← wrapper (.word "Object" :: xs)
    let (use,rest) ← right tail
    return ((x,use),rest)
  | .word start :: xs => do
    guard (start = WrapperScan.opener)
    let (x,.word "}`" :: tail) ← wrapper xs | none
    return ((x,.asText),tail)
  | _ => none

def expected : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def assertion (env : Scope) : Reader Command
  | .lp :: xs => do
    let ((x,use),tail) ← expression xs
    let .loose .. := use | none
    return (.test x use (.value (.flag true)),← close none tail)
  | .dot :: .word "throws" :: .lp :: .word error :: .comma :: .lp :: .rp ::
    .word "=>" :: .lc :: xs => do
    if let .lc :: _ := xs then none
    let ((x,use),tail) ← expression xs
    let answer ← expected error
    return (.test x use answer,← close none (← blockEnd tail))
  | .dot :: .word "sameValue" :: .lp :: .word idn :: .comma :: .decimal n :: xs => do
    let c ← env.counter idn
    guard (n ≤ 9007199254740992)
    return (.count c n,← close none xs)
  | .dot :: .word "sameValue" :: .lp :: xs => do
    let ((x,use),.comma :: tail) ← expression xs | none
    let (v,rest) ← literal tail
    return (.test x use (.value v),← close none rest)
  | _ => none

end JsProof.Test262.Wrappers.Parser
