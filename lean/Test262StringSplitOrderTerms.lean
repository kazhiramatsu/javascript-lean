import Test262StringSplitOrderRun

/-! Bind up to two closed conversion objects. Each name must be used
once in declaration order. Methods have no parameters and no free
references. Duplicate keys, missing bindings, aliases and reordering
fail before a proposal is produced. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSplitOrder.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

def result : Reader Body
  | .rc :: xs => some (.give .undef,xs)
  | .word "return" :: .lc :: .rc :: xs => do return (.fresh,← blockEnd xs)
  | .word "return" :: xs => do
    let (d,rest) ← StringSplit.Parser.primitive xs
    return (.give d,← blockEnd rest)
  | .word "throw" :: .text s :: xs => do return (.throwText s,← blockEnd xs)
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs =>
    do return (.error,← blockEnd xs)
  | _ => none

def memberKey : Reader Key
  | .word "valueOf" :: xs => some (Conversion.valueOfKey,xs)
  | .word "toString" :: xs => some (Conversion.toStringKey,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs =>
    some (StringScripts.primitiveKey,xs)
  | _ => none

def member : Reader Body
  | .colon :: .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .lc :: xs => result xs
  | _ => none

def entries (used : List Key) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: xs := ts then return ([],xs)
    let (k,rest) ← memberKey ts
    guard (!used.contains k)
    let (b,tail) ← member rest
    match tail with
    | .rc :: xs => return ([(k,b)],xs)
    | .comma :: xs =>
      let (more,last) ← entries (k :: used) n xs
      return ((k,b) :: more,last)
    | _ => none

abbrev Bindings := List (String × Entries)
abbrev Receiver := Option (String × StringCalls.Input)

def safe (name : String) (seen : List String) :=
  Realm.scriptIdentifier name && !seen.contains name

def objects (used : List String) : Nat → Reader Bindings
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    let .word kw :: .word id :: .gt :: .lc :: xs := ts | return ([],ts)
    guard ((kw = "var" ∨ kw = "let" ∨ kw = "const") ∧ safe id used)
    let (props,.semi :: tail) ← entries [] 4 xs | none
    let (more,last) ← objects (id :: used) n tail
    return ((id,props) :: more,last)

def binding (used : List String) : Reader Receiver := fun ts => do
  if let .word "var" :: .word id :: .gt :: xs := ts then
    if let some (v,.semi :: rest) := StringSplit.Parser.receiver xs then
      guard (safe id used)
      return (some (id,v),rest)
  return (none,ts)

def source (bs : Bindings) : Reader (Source × Bindings) := fun ts => do
  if let (name,fields) :: more := bs then
    if let .word id :: rest := ts then
      if id = name then return ((.object fields,more),rest)
  let (d,rest) ← StringSplit.Parser.primitive ts
  return ((.literal d,bs),rest)

def call (bs : Bindings) (bound : Receiver) :
    Reader (Source × Source × StringCalls.Input) := fun ts => do
  let (v,.dot :: .word "split" :: .lp :: xs) ← StringSplit.Parser.reference bound ts | none
  let ((sep,rest),tail) ← source bs xs
  match tail with
  | .rp :: after =>
    guard rest.isEmpty
    return ((sep,.literal .undef,v),after)
  | .comma :: ys =>
    let ((lim,[]),.rp :: after) ← source rest ys | none
    return ((sep,lim,v),after)
  | _ => none

end JsProof.Test262.StringSplitOrder.Parser
