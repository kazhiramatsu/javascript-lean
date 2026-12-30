import Test262RegExpResultProbeRun
import Test262SymbolDescriptorRead

/-! Use data literals only. Require all the attribute flags once,
allow undefined as the sole optional value, and reject helper options.
The surviving tokens belong to the following statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open SymbolDescriptor.Parser (Fields field)
open Assignments (ascii)

def safe (name : String) :=
  StringPattern.Parser.safe name && name != "INFINITY"

def finish (f : Fields) : Option Flags := do
  return ⟨← f.writable,← f.enumerable,← f.configurable,f.value.isSome⟩

def optionField (f : Fields) : Reader Fields
  | .word "value"::.colon::.word "undefined"::t => do
    guard f.value.isNone
    return ({f with value := some .undef},t)
  | .word "value"::_ => none
  | t => field f t

def options : Nat → Fields → Reader Flags
  | _,f,.rc::.rp::.semi::t => do return (← finish f,t)
  | 0,_,_ => none
  | n+1,f,t => do
    let (g,rest) ← optionField f t
    match rest with
    | .comma::more => options n g more
    | .rc::.rp::.semi::more => return (← finish g,more)
    | _ => none

def assertion (name : String) : Reader (Text × Flags)
  | .word "verifyProperty"::.lp::.word ref::.comma::.text k::.comma::.lc::t => do
    guard (ref == name)
    let (f,rest) ← options 4 {} t
    return ((k,f),rest)
  | _ => none

def owner : String → Option Site
  | "Array" => some .array
  | "Object" => some .root
  | _ => none

def permitted : Site → Text → Bool
  | .array,k => k == ascii "indices" || k == ascii "groups"
  | .root,k => !k.isEmpty && k.all (fun c => 97 ≤ c && c ≤ 122) &&
    !["length","constructor","prototype","groups","indices","value","get","set",
      "writable","enumerable","configurable","exec","index","input"].any
      (fun name => k == ascii name)

def installation (counter : String) : Reader (Site × Text)
  | .word "Object"::.dot::.word "defineProperty"::.lp::.word base::.dot::.word "prototype"::
    .comma::.text k::.comma::.lc::.word "set"::.lp::.rp::.lc::.word id::.question::
    .semi::.rc::.rc::.rp::.semi::t => do
    let site ← owner base
    guard (id == counter && permitted site k)
    return ((site,k),t)
  | _ => none

end JsProof.Test262.RegExpResultProbe
