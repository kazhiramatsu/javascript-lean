import Test262TemporalRelationsData
import Test262GlobalNames

/-!
Resolve a single family for the entire Script. All declarations
precede the assertions. Consume every operand and reject mismatched
constructor names, reserved identifiers and builtin shadowing.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (Reader take word string family)
open GeneratorMeta (V ascii key)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

namespace Parser

def localId (name : String) :=
  JsProof.Test262.Realm.scriptIdentifier name &&
    !["assert","Temporal","arguments","eval","undefined","NaN","Infinity"].contains name

def source (ts : Tokens) : Option ((Family × Source) × Tokens) := do
  if let some (input,t) := TemporalConstruct.construct ts then
    return ((input.family,.ctor input.args),t)
  let (f,t) ← family ts
  let (raw,t) ← string (← take [.dot,.word "from",.lp] t)
  return ((f,.fromText raw),← take [.rp] t)

def definition (ts : Tokens) : Option ((Bool × Family × Definition) × Tokens) := do
  let (kind,t) ← word ts
  guard (kind = "let" ∨ kind = "const")
  let (name,t) ← word t
  guard (localId name)
  let ((f,x),t) ← source (← take [.eq] t)
  return ((kind == "let",f,⟨name,x⟩),← take [.semi] t)

def rest (w : Bool) (f : Family) : Nat → Reader (List Definition)
  | 0 => fun ts => some ([],ts)
  | n+1 => fun ts => do
    if let some ((kind,other,d),t) := definition ts then
      guard (kind = w ∧ other = f)
      let (ds,t) ← rest w f n t
      return (d::ds,t)
    return ([],ts)

def sameValue := take [.word "assert",.dot,.word "sameValue",.lp]

def prelude (ts : Tokens) : Option ((Bool × Family × List Definition) × Tokens) := do
  if let some ((w,f,d),t) := definition ts then
    let (ds,t) ← rest w f 15 t
    return ((w,f,d::ds),t)
  let (f,_) ← family (← sameValue ts)
  return ((false,f,[]),ts)

def operand (f : Family) (ts : Tokens) : Option (Operand × Tokens) := do
  if let some ((other,x),t) := source ts then
    guard (other = f)
    return (.fresh x,t)
  if let some (v,t) := string ts then return (.string v,t)
  let (name,t) ← word ts
  guard (localId name)
  return (.name name,t)

end Parser

end JsProof.Test262.TemporalRelations
