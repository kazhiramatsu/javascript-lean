import Test262BinarySyntax

/-!
Object initializers and closed methods in the operator fragment.
A line terminator after return or throw cannot introduce a payload here.
Computed names are limited to the unshadowed well-known symbol.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

namespace Read
open ProtoRealm.Read (take)

def delivery (strict : Bool) : Reader Delivery
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.emptyObject,t)
  | ⟨.str s,_⟩ :: t => some (.value (.primitive (.text s)),t)
  | ⟨.word "this",_⟩ :: t => some (.receiver,t)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: t
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => some (.freshSymbol,t)
  | ⟨.word x,_⟩ :: t => do
    let .literal v ← word strict x | none
    return (.value v,t)
  | _ => none

def method (strict : Bool) (ts : Tokens) : Option (Closure × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] ts
  let ⟨.word action,_⟩ :: first :: t := t | none
  guard (!first.line && (action == "return" || action == "throw"))
  let (value,rest) ← delivery strict (first::t)
  let tail ← take [.semi,.rc] rest <|> take [.rc] rest
  return (⟨action == "throw",value⟩,tail)

def label : Reader Key
  | ⟨.word "valueOf",_⟩ :: t => some (Conversion.valueOfKey,t)
  | ⟨.word "toString",_⟩ :: t => some (Conversion.toStringKey,t)
  | ⟨.word "prop",_⟩ :: t => some (key "prop",t)
  | ⟨.lb,_⟩ :: ts => do
    let tail ← take [.word "Symbol",.dot,.word "toPrimitive",.rb] ts
    return (.symbol arithmetic.symbol,tail)
  | _ => none

def fieldValue (strict : Bool) (ts : Tokens) : Option (FieldValue × Tokens) := do
  match ts with
  | ⟨.word "function",_⟩ :: _ =>
    let (c,t) ← method strict ts
    return (.method c,t)
  | ⟨.word x,_⟩ :: t =>
    match ← word strict x with
    | .name name => return (.variableRef name,t)
    | .literal v => return (.constant v,t)
    | _ => none
  | ⟨.str s,_⟩ :: t => return (.constant (.primitive (.text s)),t)
  | _ => none

def fields (strict : Bool) : Nat → Reader Fields
  | _,⟨.rc,_⟩ :: t => some ([],t)
  | 0,_ => none
  | fuel+1,ts => do
    let (k,t) ← label ts
    let (value,t) ← fieldValue strict (← take [.colon] t)
    match t with
    | ⟨.rc,_⟩ :: rest => return ([(k,value)],rest)
    | ⟨.comma,_⟩ :: rest =>
      let (more,tail) ← fields strict fuel rest
      return ((k,value)::more,tail)
    | _ => none

def referenceTail (name : String) (ts : Tokens) : Option (Expr × Tokens) := do
  guard (Realm.scriptIdentifier name)
  match ts with
  | ⟨.dot,_⟩ :: ⟨.word "prop",_⟩ :: t => return (.property name "prop",t)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => return (.call name,t)
  | _ => none

def statementStart : Tokens → Bool
  | ⟨.lc,_⟩ :: _ | ⟨.word "function",_⟩ :: _ => false
  | _ => true

theorem computed_name (t : Tokens) :
    label (⟨.lb,false⟩::⟨.word "Symbol",false⟩::⟨.dot,false⟩::
      ⟨.word "toPrimitive",false⟩::⟨.rb,false⟩::t) =
        some (.symbol arithmetic.symbol,t) := rfl

theorem restricted_return (s : Bool) (t : Tokens) :
    method s (⟨.word "function",false⟩::⟨.lp,false⟩::⟨.rp,false⟩::⟨.lc,false⟩::
      ⟨.word "return",false⟩::⟨.word "0",true⟩::t) = none := rfl

end Read

end JsProof.Test262.BinaryScript
