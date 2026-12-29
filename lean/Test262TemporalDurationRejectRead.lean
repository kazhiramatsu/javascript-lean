import Test262TemporalDurationRejectLiteral

/-!
Check the full chain of calls, identifiers and callback boundaries.
Ordinary messages are inert. In a template the only interpolation is
the overflow parameter of the enclosing forEach, a primitive string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalLex (Reader take arrow word string)

namespace Read

def subs (bound : Bool) : List Char → Bool
  | [] => true
  | '$'::'{'::'o'::'v'::'e'::'r'::'f'::'l'::'o'::'w'::'}'::tail => bound && subs bound tail
  | '$'::'{'::_ => false
  | _::tail => subs bound tail

def template (bound : Bool) (s : String) : Bool :=
  let marker := bytes (TemporalInfinity.mark "")
  (bytes s).take marker.length == marker && subs bound ((bytes s).drop marker.length)

def message (bound : Bool) (ts : Tokens) : Option Tokens := do
  if let some (_,t) := string ts then return t
  let (s,t) ← word ts
  guard (template bound s)
  return t

def start : Reader (TemporalInvalid.Op × Fault) := fun ts => do
  let (error,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let fault ← match error with
    | "TypeError" => some Fault.type
    | "RangeError" => some Fault.range
    | _ => none
  let t ← arrow (← take [.comma,.lp,.rp] t)
  let (m,t) ← word (← take [.word "instance",.dot] t)
  let op ← match m with
    | "add" => some TemporalInvalid.Op.add
    | "subtract" => some TemporalInvalid.Op.subtract
    | "with" => some TemporalInvalid.Op.withFields
    | _ => none
  return ((op,fault),← take [.lp] t)

def finish (overflow : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if overflow then take [.comma,.lc,.word "overflow",.rc] ts else some ts
  let t ← take [.rp] t
  let t ← match take [.comma] t with
    | some t => message overflow t
    | none => some t
  take [.rp,.semi] t

def series (op : TemporalInvalid.Op) : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((m,f),t) ← start ts
    guard (m = op)
    let (a,t) ← argument t
    return ⟨a,f⟩ :: (← series op n (← finish false t))

def callback (param : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.dot,.word "forEach",.lp,.lp,.word param,.rp] ts
  take [.lc] (← arrow t)

def objects (ts : Tokens) : Option (TemporalInvalid.Op × Body) := do
  let (as,t) ← items shape 32 ts
  let ((op,f),t) ← start (← callback "badObject" t)
  let t ← finish false (← take [.word "badObject"] t)
  let [] ← take [.rc,.rp,.semi] t | none
  return (op,.objects as f)

def overflow (ts : Tokens) : Option (TemporalInvalid.Op × Body) := do
  let (modes,t) ← items string 16 ts
  let ((op,f),t) ← start (← callback "overflow" t)
  let (a,t) ← argument t
  let [] ← take [.rc,.rp,.semi] (← finish true t) | none
  return (op,.overflow modes ⟨a,f⟩)

def statements (ts : Tokens) : Option (TemporalInvalid.Op × Body) := do
  if let some t := take [.lb] ts then return ← objects t <|> overflow t
  let ((op,f),t) ← start ts
  let (a,t) ← argument t
  let qs ← series op 24 (← finish false t)
  return (op,.series (⟨a,f⟩::qs))

end Read

def parse (ts : Tokens) : Option Program := do
  let _ ← take [.word "const",.word "instance",.eq,.word "new"] ts
  let (b,t) ← TemporalInvalid.Read.fixture ts
  let (op,body) ← Read.statements t
  return ⟨⟨⟨b.input.family,op⟩,b.input⟩,body⟩

end JsProof.Test262.TemporalDurationReject
