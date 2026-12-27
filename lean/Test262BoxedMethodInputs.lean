import Test262BoxedMethodRun

/-! Literal constructor inputs. A nonnumeric conversion of Number,
an explicit radix or a user-defined argument expression is outside
this fragment. The Date constructor is applied to 0 or no arguments. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.BoxedMethod.Parser
open BoxedBrand
open Values (Datum Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def literal : Reader Datum
  | .word "Number" :: .dot :: .word "POSITIVE_INFINITY" :: xs => some (.number .posInfinity,xs)
  | .word "Number" :: .dot :: .word "NEGATIVE_INFINITY" :: xs => some (.number .negInfinity,xs)
  | xs => BigIntConversion.Parser.literal xs

def family : String → Option Family
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Number" => some .number
  | _ => none

def method : Family → String → Option Method
  | .boolean,"valueOf" => some .booleanValue
  | .boolean,"toString" => some .booleanText
  | .number,"valueOf" => some .numberValue
  | .string,"toString" => some .stringText
  | .string,"valueOf" => some .stringValue
  | _,_ => none

def reference : Reader Method
  | .word base :: .dot :: .word "prototype" :: .dot :: .word name :: tail => do
    return (← method (← family base) name,tail)
  | _ => none

def input : Reader Input
  | .rp :: rest => some (.primitive .undef,rest)
  | .word "new" :: .word "Object" :: .lp :: .rp :: .rp :: xs => some (.emptyObject,xs)
  | xs => do
    let (d,.rp :: rest) ← literal xs | none
    return (.primitive d,rest)

def receiver : Reader Receiver
  | .word "new" :: .word "Boolean" :: .lp :: xs => do
    let (x,rest) ← input xs
    return (.boolean x,rest)
  | .word "new" :: .word "Number" :: .lp :: .rp :: xs => some (.number .posZero,xs)
  | .word "new" :: .word "Number" :: .lp :: xs => do
    let (.number n,.rp :: rest) ← literal xs | none
    return (.number n,rest)
  | .word "new" :: .word "String" :: .lp :: .rp :: xs => some (.string [],xs)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: xs => some (.string s,xs)
  | .word "new" :: .word "Object" :: .lp :: .rp :: xs => some (.ordinary,xs)
  | .word "new" :: .word "Date" :: .lp :: .rp :: xs => some (.date false,xs)
  | .word "new" :: .word "Date" :: .lp :: .decimal 0 :: .rp :: xs => some (.date true,xs)
  | .lc :: .word "x" :: .colon :: xs => do
    let (value,.rc :: rest) ← literal xs | none
    return (.literal value,rest)
  | _ => none

def args : Reader (List Datum)
  | .lp :: .rp :: rest => some ([],rest)
  | .lp :: xs => do
    let (v,.rp :: rest) ← literal xs | none
    return ([v],rest)
  | _ => none

def constructed : Reader Receiver
  | .lp :: xs => do
    let (r,.rp :: rest) ← receiver xs | none
    return (r,rest)
  | xs => receiver xs

def target : Reader (Option Receiver × Method) := fun ts => do
  if let some (m,tail) := reference ts then return ((none,m),tail)
  let (r,.dot :: .word name :: tail) ← constructed ts | none
  let f ← match r with
    | .boolean _ => some Family.boolean
    | .number _ => some .number
    | .string _ => some .string
    | _ => none
  return ((some r,← method f name),tail)

def direct : Reader Direct
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((base,m),xs) ← target xs
    let (params,.comma :: rest) ← args xs | none
    let (expected,tail) ← literal rest
    return (⟨m,base,params,expected⟩,← close none tail)
  | _ => none

def keyName (text : Text) : Option String :=
  if text = Assignments.ascii "valueOf" then some "valueOf"
  else if text = Assignments.ascii "toString" then some "toString" else none

def borrowed : Reader Borrowed
  | .word "Number" :: .dot :: .word "prototype" :: .dot :: .word "toString" :: xs =>
    some (.numberText,xs)
  | xs => do
    let (m,rest) ← reference xs
    return (.ordinary m,rest)

def setup (name : String) (r : Receiver) : Reader Transfer
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word base :: .comma ::
    .text text :: .comma :: .lc :: .word "value" :: .colon :: xs => do
    guard (base = name)
    let key ← keyName text
    let (m,.rc :: .rp :: .semi :: tail) ← borrowed xs | none
    return (⟨r,.define,key,m⟩,tail)
  | .word base :: .dot :: .word key :: .gt :: xs => do
    guard (base = name ∧ allowed key)
    let (m,.semi :: tail) ← borrowed xs | none
    return (⟨r,.assign,key,m⟩,tail)
  | _ => none

def bind : Reader (String × Transfer)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (Realm.scriptIdentifier name)
    let (r,.semi :: tail) ← receiver xs | none
    let (x,rest) ← setup name r tail
    return ((name,x),rest)
  | _ => none

end JsProof.Test262.BoxedMethod.Parser
