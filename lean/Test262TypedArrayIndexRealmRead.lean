import Test262TypedArrayIndexRealmName

/-! Capture the input, computed constructor selection, optional live
descriptor lookup, host intervention and every detached operation
from the complete callback. The methods creating TypeErrors and the
asserted error constructors are from the caller's realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayIndexRealm
open Objects
open TypedArrayFamily (Family)
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (declaration distinct)
open Values (Datum)

abbrev lexAll := TypedArrayResizeScan.lexAll

inductive Operation where
  | probe (query : TypedArrayIndex.Query)
  | delete (key : Key) (expected : Bool)
  | put (key : Key) (value : Datum)
  | define (owner expected : Site) (before after : Key)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  cells : List Datum
  actions : List Operation
  deriving Repr, Lean.ToExpr

namespace Parser

abbrev Capture := Option (String × Key)

def original (sample : String) (xs : Tokens) : Option (Capture × Tokens) := do
  let some (name,rest) := declaration xs | return (none,xs)
  let (key,.semi :: tail) ← TypedArrayIndex.Parser.descriptor sample rest | none
  return (some (name,key),tail)

def intrinsic (realm field : String) : Reader Site
  | .word name :: .dot :: .word member :: xs =>
    if name == realm && member == field then some (.other,xs)
    else if name == field then some (.caller,.dot :: .word member :: xs)
    else none
  | .word name :: xs => if name == field then some (.caller,xs) else none
  | _ => none

def instruction (realm sample : String) (capture : Capture) : Reader Operation
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "delete" :: xs => do
    let scope : TypedArrayOrdinary.Parser.Scope := {view := sample}
    let (.fixed key,.comma :: .word expected :: xs) ←
      TypedArrayDelete.Parser.reference scope (.word "delete" :: xs) | none
    guard (expected == "true" || expected == "false")
    return (.delete key (expected == "true"),← TypedArrayOrdinary.Parser.message scope xs)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (expected,.comma :: .word "function" :: .lp :: .rp :: .lc :: xs) ←
      intrinsic realm "TypeError" xs | none
    let (owner,.dot :: .word "defineProperty" :: .lp :: .word dst :: .comma :: xs) ←
      intrinsic realm "Object" xs | none
    let (desc,src) ← capture
    let (k,.comma :: .word rhs :: .rp :: .semi :: .rc :: .rp :: .semi :: tail) ←
      TypedArrayIndex.Parser.key xs | none
    guard (dst == sample && desc == rhs)
    return (.define owner expected src k,tail)
  | .word "assert" :: xs => do
    let (q,tail) ← TypedArrayIndex.Parser.assertion sample [] (.word "assert" :: xs)
    return (.probe q,tail)
  | .word dst :: .lb :: xs => do
    guard (dst == sample)
    let (key,.rb :: .gt :: xs) ← TypedArrayIndex.Parser.key xs | none
    let (value,.semi :: tail) ← TypedArrayIndex.Parser.literal xs | none
    return (.put key value,tail)
  | _ => none

def actions (realm sample : String) (capture : Capture) : Nat → Reader (List Operation)
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,xs => do
    let (action,rest) ← instruction realm sample capture xs
    let (more,tail) ← actions realm sample capture n rest
    return (action :: more,tail)

def uses : Operation → Bool
  | .define .. => true
  | _ => false

end Parser

def readProgram (ts : Tokens) : Option Program := do
  let (realm,.word "$262" :: .dot :: .word "createRealm" :: .lp :: .rp :: .dot ::
    .word "global" :: .semi :: xs) ← declaration ts | none
  let ((family,factory,none),xs) ← TypedArrayDetach.Parser.start xs | none
  guard (family == .numeric || family == .big)
  let (selected,.word base :: .lb :: .word source :: .dot :: .word "name" :: .rb ::
    .semi :: xs) ← declaration xs | none
  guard (base == realm && source == factory)
  let (view,xs) ← declaration xs
  let (data,xs) ← TypedArrayIndex.Parser.ctor family selected none xs
  let (capture,xs) ← Parser.original view xs
  let (true,xs) ← TypedArrayIndex.Parser.detach view xs | none
  let (commands,tail) ← Parser.actions realm view capture (xs.length+1) xs
  guard (TypedArrayIndex.Parser.finish false tail && !commands.isEmpty)
  guard (distinct ([realm,factory,selected,view] ++ (capture.map Prod.fst).toList))
  guard (commands.any Parser.uses == capture.isSome)
  return ⟨family,data,commands⟩

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayIndexRealm
