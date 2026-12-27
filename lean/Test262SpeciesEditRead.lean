import Test262SpeciesEditSyntax

/-! Parse all tokens of the script, including every argument, asserted
exception and optional message. Unbound references fail during execution.
The direct method form requires an array. A borrowed method can also
take an array-like object or a revoked proxy. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SpeciesEdits

namespace Parser

def method : String → Option Method
  | "slice" => some (.cut .slice)
  | "splice" => some (.cut .splice)
  | "concat" => some .concat
  | _ => none

def argument : Reader Initializer := fun ts => do
  let (value,tail) ← SpeciesScripts.Parser.atom ts
  match value with
  | .array .. | .scalar _ | .named _ => return (value,tail)
  | _ => none

private def arguments : Nat → Reader (List Initializer)
  | _, .rp :: .semi :: tail => some ([],tail)
  | 0, _ => none
  | n+1, xs => do
    let (a,tail) ← argument xs
    match tail with
    | .rp :: .semi :: rest => return ([a],rest)
    | .comma :: rest =>
      let (as,last) ← arguments n rest
      return (a :: as,last)
    | _ => none

def args (ts : Tokens) : Option (List Initializer × Tokens) := arguments ts.length ts

private def receiver : Reader Reference := fun ts => do
  let (r,tail) ← SpeciesScripts.Parser.reference ts
  match r with
  | .name _ | .proxy _ => return (r,tail)
  | _ => none

def call : Reader Call
  | .word "Array" :: .dot :: .word "prototype" :: .dot :: .word name ::
      .dot :: .word "call" :: .lp :: ts => do
    let (r,rest) ← receiver ts
    let (as,tail) ← match rest with
      | .rp :: .semi :: after => some ([],after)
      | .comma :: more => args more
      | _ => none
    return (⟨← method name,r,true,as⟩,tail)
  | ts => do
    let (r,.dot :: .word name :: .lp :: rest) ← receiver ts | none
    let (as,tail) ← args rest
    return (⟨← method name,r,false,as⟩,tail)

private def fault : String → Option Fault
  | "Test262Error" => some .harness
  | "TypeError" => some .typeError
  | "RangeError" => some .range
  | _ => none

private def binding (fresh : Bool) (id : String) : Reader Statement := fun ts => do
  guard (SpeciesScripts.Parser.name id)
  let (c,tail) ← call ts
  return (.invoke fresh id c,tail)

private def localStatement : Reader Statement
  | .word "var" :: .word id :: .gt :: ts => binding true id ts
  | .word id :: .gt :: ts => binding false id ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind ::
      .comma :: .word "function" :: .lp :: .rp :: .lc :: ts => do
    let (c,.rc :: tail) ← call ts | none
    return (.throws (← fault kind) c,← AccessorScripts.Parser.endAssertion tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .lb ::
      .decimal n :: .rb :: .comma :: ts => do
    guard (SpeciesScripts.Parser.name id && n ≤ Objects.ArraySearch.limit)
    let (value,tail) ← SearchScripts.Parser.scalar ts
    return (.index id n value,← AccessorScripts.Parser.endAssertion tail)
  | _ => none

def statement : Reader Statement := fun ts => do
  if let some answer := localStatement ts then return answer
  let (s,tail) ← SpeciesScripts.Parser.statement ts
  guard (Statement.common s).supported
  return (.common s,tail)

private def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements n tail)

def all (ts : Lex.Tokens) := statements ts.length (ts.map Lex.Token.kind)

end Parser

def parse (cross : Bool) (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.all ts
  guard (admitted cross ss)
  return ss

theorem admitted_source {cross : Bool} {ts : Lex.Tokens} {ss : List Statement}
    (ok : parse cross ts = some ss) : admitted cross ss = true := by
  obtain ⟨items,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases closed : admitted cross items with
  | false => rw [closed] at rest; cases rest
  | true => rw [closed] at rest; cases rest; exact closed

theorem exclusive {ts : Lex.Tokens} {ss : List Statement} (ok : parse true ts = some ss) :
    parse false ts = none := by
  obtain ⟨items,raw,rest⟩ := Objects.Assign.bind_some_iff.mp ok
  cases closed : admitted true items with
  | false => rw [closed] at rest; cases rest
  | true => rw [parse,raw]; dsimp only [Bind.bind,Option.bind];rw [disjoint closed]; rfl

end JsProof.Test262.SpeciesEdits
