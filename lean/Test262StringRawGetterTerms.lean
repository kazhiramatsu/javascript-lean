import Test262StringRawGetterRun

/-! Only plain, initially accessor-free objects can be changed. In
particular no Array exotic length operation is assumed to be ordinary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringRawGetter.Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open StringCalls.Parser (datum)

def initialValue : Reader StringRaw.Template
  | .lc::.rc::t => some (.direct (.plain (.simple (.bare false))),t)
  | .lc::.word "raw"::.colon::.lc::.rc::.rc::t => some (.wrapper (.fields []),t)
  | .lc::.word "raw"::.colon::.lc::.word "length"::.colon::.decimal n::.rc::.rc::t => do
    guard (n ≤ 9007199254740991)
    return (.wrapper (.fields [(Objects.Assign.lengthKey,.plain (datum (.number (.ofNat n))))]),t)
  | _ => none

def site (inner : Bool) (k : Text) : Option Site := do
  if !inner then
    guard (k = Site.raw.text)
    return .raw
  if k = Site.length.text then return .length
  let [u] := k | none
  let s := Site.index (u-48)
  guard (u ≤ 57 ∧ k = s.text)
  return s

def owner (name : String) : Reader Bool
  | .word used::.dot::.word "raw"::t => if used = name then some (true,t) else none
  | .word used::t => if used = name then some (false,t) else none
  | _ => none

def attributes : Reader Bool
  | .lc::.word "get"::.colon::.word "function"::.lp::.rp::.lc::.word "throw"::.word "new"::
      .word "Test262Error"::.lp::.rp::.semi::.rc::t => do
    match t with
    | .rc::more => return (false,more)
    | .comma::.word "configurable"::.colon::.word "true"::.rc::more => return (true,more)
    | _ => none
  | _ => none

def definition (name : String) : Reader Slot
  | .word "Object"::.dot::.word "defineProperty"::.lp::t => do
    let (inner,.comma::.text k::.comma::t) ← owner name t | none
    let (config,.rp::.semi::t) ← attributes t | none
    return (⟨← site inner k,config⟩,t)
  | _ => none

def asserted (name : String) : Reader StringCodes.Expected
  | .word "assert"::.dot::.word "throws"::.lp::.word ctor::.comma::.word "function"::.lp::
      .rp::.lc::.word "String"::.dot::.word "raw"::.lp::.word used::.rp::.semi::.rc::.rp::.semi::t => do
    guard (name = used)
    return (← StringCodes.exception ctor,t)
  | _ => none

def bracket (name : String) : Reader Site := fun ts => do
  let (inner,.lb::.text k::.rb::t) ← owner name ts | none
  return (← site inner k,t)

def repair (name : String) (s : Slot) : Reader Step
  | .word "delete"::t => do
    let (a,.semi::t) ← bracket name t | none
    let (b,.gt::.text value::.semi::t) ← bracket name t | none
    guard (s.configurable = true ∧ a = s.site ∧ b = a)
    return (.replace a value,t)
  | _ => none

end JsProof.Test262.StringRawGetter.Parser
