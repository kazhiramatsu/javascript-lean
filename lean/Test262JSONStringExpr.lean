import Test262JSONStringifyRun
import Test262JSONReviverRead
import Test262JSONMemberRead

/-! A closed literal and binding reader. Arbitrary calls, object
prototype-setting literal syntax and dynamic accessors are excluded.
Fractional literals are rounded by the shared decimal converter. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.JSONStringify
open BoundInvocation (Reader Input)
open Values (Text)
open JSONStringValue (Tag Term)
open GeneratorMeta (ascii)
open PrototypeGuards (consume)

abbrev lexAll := NumberRange.lexAll

def scalar : Reader JSONDirect.Literal
  | .word "#big" :: .number n :: rest => some (.plain (.big n),rest)
  | .minus :: .word "#big" :: .number n :: rest => some (.plain (.big (-(n : Int))),rest)
  | ts => JSONDirect.literal ts

def label : Reader Text
  | .str text :: ts => some (text,ts)
  | .number n :: ts => some (Objects.Reviver.index n,ts)
  | .word name :: ts => do
    guard (JSONMember.propertyName name)
    return (ascii name,ts)
  | _ => none

def cells (term : Reader Term) : Nat → Reader (List (Option Term))
  | 0,_ => none
  | _+1,.rb :: rest => some ([],rest)
  | n+1,.comma :: rest => do
    let (xs,tail) ← cells term n rest
    return (none :: xs,tail)
  | n+1,ts => do
    let (value,rest) ← term ts
    match rest with
    | .rb :: tail => return ([some value],tail)
    | .comma :: tail =>
      let (xs,tail) ← cells term n tail
      return (some value::xs,tail)
    | _ => none

def fields (term : Reader Term) : Nat → Reader (List (Text × Term))
  | 0,_ => none
  | _+1,.rc :: rest => some ([],rest)
  | n+1,ts => do
    let (key,.colon :: ts) ← label ts | none
    guard (key != ascii "__proto__")
    let (value,rest) ← term ts
    match rest with
    | .rc :: tail => return ([(key,value)],tail)
    | .comma :: tail =>
      let (xs,tail) ← fields term n tail
      return ((key,value)::xs,tail)
    | _ => none

def box (tag : Tag) (ts : Input) : Option (Term × Input) := do
  let (v,.rp :: rest) ← scalar ts | none
  return (.boxed tag v,rest)

def term : Nat → Reader Term
  | 0,_ => none
  | n+1,.lb :: ts => do
    let (values,rest) ← cells (term n) 1025 ts
    return (.array values,rest)
  | n+1,.lc :: ts => do
    let (values,rest) ← fields (term n) 1025 ts
    return (.record values,rest)
  | _+1,.word "function" :: .lp :: .rp :: .lc :: .rc :: rest => some (.emptyFunction,rest)
  | _+1,.word "Symbol" :: .lp :: .rp :: rest
  | _+1,.word "Symbol" :: .lp :: .str _ :: .rp :: rest => some (.symbol,rest)
  | _+1,.word "new" :: .word "Array" :: .lp :: .number n :: .rp :: rest => some (.sparse n,rest)
  | _+1,.word "new" :: .word "Number" :: .lp :: ts => box .number ts
  | _+1,.word "new" :: .word "String" :: .lp :: ts => box .string ts
  | _+1,.word "new" :: .word "Boolean" :: .lp :: ts => box .boolean ts
  | _+1,.word "Object" :: .lp :: ts => box .object ts
  | _+1,ts => do
    if let some (literal,tail) := scalar ts then return (.literal literal,tail)
    let .word name :: tail := ts | none
    guard (BoundInvocation.identifier name)
    return (.variableRef name,tail)

def trailing : Input → Option Input
  | .rp :: tail | .comma :: .rp :: tail => some tail
  | _ => none

def args : Reader Args
  | .word "JSON" :: .dot :: .word "stringify" :: .lp :: ts => do
    if let .rp :: tail := ts then return ({value := JSONStringValue.undef},tail)
    let (value,ts) ← term 64 ts
    if let some tail := trailing ts then return ({value},tail)
    let .comma :: ts := ts | none
    let (replacer,ts) ← term 64 ts
    if let some tail := trailing ts then return ({value,replacer},tail)
    let .comma :: ts := ts | none
    let (space,ts) ← term 64 ts
    return (⟨value,replacer,space⟩,← trailing ts)
  | _ => none

end JsProof.Test262.JSONStringify
