import Test262TemporalRelativeShapeSyntax

/-!
Parse literal records including the empty one. Every subsequent assertion must use the same operation and unit. A number loop consumes the array in source order and only uses the unshadowed loop variable.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeShape
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Atom Bag Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Home Operands Constructed Second)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

open TemporalLex (take word Reader endTest)

def record (ts : Tokens) : Option (Bag × Tokens) := do
  let t ← take [.colon] ts
  let (xs,t) ← if let some rest := take [.lc,.rc] t then some ([],rest)
    else TemporalTypes.Read.literal t
  return (xs,← endTest (← take [.rc,.rp] t))

def repeated (first : String) (second : Option String) (m : Method) (unit : Text) :
    Nat → Tokens → Option (List Bag)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ((op,u),t) ← prefixOf first second ts
    guard (op = m ∧ u = unit)
    let (xs,t) ← record t
    return xs :: (← repeated first second m unit fuel t)

def array : Nat → Reader (List Int)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let some t := take [.rb,.semi] ts then return ([],t)
    let (.int n,t) ← TemporalTypes.Read.fieldValue ts | none
    if let some rest := take [.rb,.semi] t then return ([n],rest)
    let (xs,t) ← array fuel (← take [.comma] t)
    return (n::xs,t)

def parse (ts : Tokens) : Option Program := do
  let ((id,x),t) ← declaration ts
  if let some start := take [.word "const",.word "numbers",.eq,.lb] t then
    let (ns,t) ← array 512 start
    let t ← take [.word "for",.lp,.word "const",.word "relativeTo",.word "of",.word "numbers",.rp,.lc] t
    let ((m,u),t) ← prefixOf id none t
    let [] ← take [.rc,.rp,.comma,.word (TemporalInvalid.tag 1),.rp,.semi,.rc] t | none
    return ⟨x,none,m,u,.loop ns⟩
  let (second,t) ← if let some (y,rest) := declaration t then some (some y,rest)
    else some (none,t)
  guard (second.map Prod.fst ≠ some id)
  let other := second.map Prod.fst
  let ((m,u),t) ← prefixOf id other t
  let (xs,t) ← record t
  let rows ← repeated id other m u 512 t
  return ⟨x,second.map Prod.snd,m,u,.bags (xs::rows)⟩

end JsProof.Test262.TemporalRelativeShape
