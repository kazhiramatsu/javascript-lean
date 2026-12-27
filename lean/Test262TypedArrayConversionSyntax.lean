import Test262TypedArrayConversionBody
import Test262TypedArrayConversionScan
import Test262DataViewConversionSyntax

/-! A complete helper call with a closed anonymous callback. All bindings
are checked for shadowing. The permitted diagnostic expressions append
only primitive values and strings, without invoking any user code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayConversion

abbrev lexAll := TypedArrayConversionScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)

structure Context where
  ctor : String
  input : String
  expected : String
  initial : Option String

def Context.allows (c : Context) (extra : List String) :=
  DataViewConversion.Parser.names ([c.ctor,c.input,c.expected] ++ c.initial.toList ++ extra)

def beginCall : Reader Context
  | .word "testTypedArrayConversions" :: .lp :: .word "byteConversionValues" ::
    .comma :: .word "function" :: .lp :: .word ctor :: .comma :: .word x ::
    .comma :: .word y :: xs => do
    let (prior,tail) ← match xs with
      | .rp :: .lc :: rest => some (none,rest)
      | .comma :: .word z :: .rp :: .lc :: rest => some (some z,rest)
      | _ => none
    return (⟨ctor,x,y,prior⟩,tail)
  | _ => none

def endCall (p : Program) : Tokens → Bool
  | [.rc,.rp,.semi] => true
  | [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,.text s,.rb,.rp,.semi] =>
    -- The two-parameter helper ignores these side-effect-free extra arguments.
    match p.action with
    | .replace .define => decide (s = Assignments.ascii "immutable")
    | _ => false
  | _ => false

def message (c : Context) : Tokens → Option Tokens
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | .comma :: .word x :: .sign false :: .text _ :: .sign false :: .word y ::
    .rp :: .semi :: tail
  | .comma :: .text _ :: .sign false :: .word x :: .sign false :: .text _ ::
    .sign false :: .word y :: .sign false :: .text _ :: .rp :: .semi :: tail =>
    if x == c.input && y == c.expected then some tail else none
  | _ => none

def assertion (c : Context) (target : String) : Reader Claim
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual ::
    .lb :: .decimal 0 :: .rb :: .comma :: .word y :: tail => do
    guard (actual == target)
    let want ← if y == c.expected then some Claim.converted
      else if c.initial == some y then some Claim.initial
      else if y == "null" then some Claim.null else none
    return (want,← message c tail)
  | _ => none

def fromList (ctor value : String) : Reader String
  | .word "var" :: .word name :: .gt :: .word "new" :: .word factory ::
    .lp :: .lb :: .word operand :: .rb :: .rp :: .semi :: rest => do
    guard (ctor == factory && value == operand)
    return (name,rest)
  | _ => none

def indexWrite (target input : String) : Tokens → Option Tokens
  | .word dest :: .lb :: .decimal 0 :: .rb :: .gt :: .word x :: .semi :: rest =>
    if dest == target && x == input then some rest else none
  | _ => none

def change (c : Context) (target : String) : Reader Mutation
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word dest ::
    .comma :: .text key :: .comma :: .lc :: .word "value" :: .colon ::
    .word x :: .rc :: .rp :: .semi :: tail => do
    guard (dest == target && x == c.input && decide (key = Assignments.ascii "0"))
    return (.define,tail)
  | .word dest :: .dot :: .word "fill" :: .lp :: .word x :: .rp :: .semi :: tail => do
    guard (dest == target && x == c.input)
    return (.fill,tail)
  | .word dest :: .dot :: .word "set" :: .lp :: .lb :: .word x :: .rb ::
    .rp :: .semi :: tail => do
    guard (dest == target && x == c.input)
    return (.set,tail)
  | xs => do return (.indexed,← indexWrite target c.input xs)

def outcome (c : Context) (name : String) : Tokens → Option ((Action × String) × Tokens)
  | .word "var" :: .word other :: .gt :: .word src :: .dot :: .word "map" ::
    .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .word x ::
    .semi :: .rc :: .rp :: .semi :: tail => do
    guard (c.allows [name,other] && src == name && x == c.input)
    return ((.map,other),tail)
  | xs => do
    let (op,rest) ← change c name xs
    return ((.replace op,name),rest)

def single (c : Context) (xs : Tokens) : Option (Program × Tokens) := do
  let (name,xs) ← fromList c.ctor (c.initial.getD c.input) xs
  guard (c.allows [name])
  let ((action,seen),xs) ← if c.initial.isNone then some ((Action.construct,name),xs)
    else outcome c name xs
  let (claim,tail) ← assertion c seen xs
  return (⟨action,[claim]⟩,tail)

def transfer (c : Context) (src dest : String) : Reader Claim
  | .word d :: .dot :: .word "set" :: .lp :: .word s :: .rp :: .semi :: tail => do
    guard (d == dest && s == src)
    assertion c dest tail
  | _ => none

def floating (c : Context) : Reader Program
  | .word "if" :: .lp :: .word ctor :: .equal true false :: .word "Float64Array" ::
    .rp :: .lc :: .word "return" :: .semi :: .rc :: xs => do
    let some prior := c.initial | none
    guard (ctor == c.ctor)
    let (source,xs) ← fromList "Float64Array" c.input xs
    let (target,xs) ← fromList c.ctor prior xs
    guard (c.allows [source,target])
    let (claim,rest) ← transfer c source target xs
    return (⟨.copy,[claim]⟩,rest)
  | _ => none

end Parser
end JsProof.Test262.TypedArrayConversion
