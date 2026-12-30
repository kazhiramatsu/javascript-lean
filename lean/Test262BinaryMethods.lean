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
  | ⟨.minus,_⟩ :: ⟨.word token,_⟩ :: t => do
    let .literal (.primitive (.number n)) ← word strict token | none
    return (.value (.primitive (.number n.negate)),t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.emptyObject,t)
  | ⟨.str s,_⟩ :: t => some (.value (.primitive (.text s)),t)
  | ⟨.word "this",_⟩ :: t => some (.receiver,t)
  | ⟨.word "Object",_⟩ :: ⟨.lp,_⟩ :: ⟨.word n,_⟩ :: ⟨.rp,_⟩ :: t => do
    let .literal v ← word strict n | none
    return (.boxed v,t)
  | ⟨.word "new",_⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t
  | ⟨.word "new",_⟩ :: ⟨.word "Test262Error",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: t =>
    some (.harnessError,t)
  | ⟨.word "new",_⟩ :: ⟨.word x,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => do
    guard (Realm.scriptIdentifier x)
    return (.construct x,t)
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: t
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => some (.freshSymbol,t)
  | ⟨.word x,_⟩ :: t => do
    let .literal v ← word strict x | none
    return (.value v,t)
  | _ => none

def traceUpdate : Reader (String × Text)
  | ⟨.word x,_⟩ :: ⟨.addEq,_⟩ :: ⟨.str s,_⟩ :: ⟨.semi,_⟩ :: t => do
    guard (Realm.scriptIdentifier x)
    return ((x,s),t)
  | _ => none

def methodBody (strict : Bool) (source : Option Text) (ts : Tokens) : Option (Closure × Tokens) := do
  if let ⟨.rc,_⟩ :: t := ts then return (⟨false,.emptyBody,none,source⟩,t)
  let (update,t) := match traceUpdate ts with
    | some (event,tail) => (some event,tail)
    | none => (none,ts)
  let ⟨.word action,_⟩ :: first :: t := t | none
  guard (!first.line && (action == "return" || action == "throw"))
  let (value,rest) ← delivery strict (first::t)
  let tail ← take [.semi,.rc] rest <|> take [.rc] rest
  return (⟨action == "throw",value,update,source⟩,tail)

def method (strict : Bool) (ts : Tokens) : Option (Closure × Tokens) := do
  let ⟨.word kw,_⟩ :: t := ts | none
  guard (FunctionText.recognizes kw)
  methodBody strict (FunctionText.spelling kw) (← take [.lp,.rp,.lc] t)

def hoisted (strict : Bool) : Reader Statement
  | ⟨.word kw,_⟩ :: ⟨.word x,_⟩ :: ts => do
    guard (FunctionText.recognizes kw && Realm.scriptIdentifier x)
    let (body,t) ← methodBody strict (FunctionText.spelling kw) (← take [.lp,.rp,.lc] ts)
    return (.hoisted x body,t)
  | _ => none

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
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => return (.emptyObject,t)
  | ⟨.word x,_⟩ :: t =>
    if FunctionText.recognizes x then
      let (c,t) ← method strict ts
      return (.method c,t)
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

def immediate (strict : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let ⟨.word kw,_⟩ :: t := ts | none
  guard (FunctionText.recognizes kw)
  let t ← take [.lp,.rp,.lc] t
  let (event,t) ← traceUpdate t
  let ⟨.word action,_⟩ :: head :: more := t | none
  guard (!head.line)
  if action == "throw" then
    let (v,rest) ← delivery strict (head::more)
    guard (!(v matches .receiver))
    return (.immediateThrow event v,← take [.semi,.rc,.rp,.lp,.rp] rest)
  guard (action == "return")
  let rest ← take [.lc] (head::more)
  let (k,rest) ← label rest
  let (c,rest) ← method strict (← take [.colon] rest)
  return (.immediate event k c,← take [.rc,.semi,.rc,.rp,.lp,.rp] rest)

def referenceTail (name : String) (ts : Tokens) : Option (Expr × Tokens) := do
  guard (Realm.scriptIdentifier name)
  match ts with
  -- Leave the assignment token in the stream. A subsequent call still
  -- belongs to atom, which applies the method to the actual receiver.
  | ⟨.dot,_⟩ :: ⟨.word "toString",_⟩ :: ⟨.eq,line⟩ :: t =>
    return (.property name "toString",⟨.eq,line⟩ :: t)
  | ⟨.dot,_⟩ :: ⟨.word "prop",_⟩ :: t => return (.property name "prop",t)
  | ⟨.dot,_⟩ :: ⟨.word "valueOf",_⟩ :: t => return (.property name "valueOf",t)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: t => return (.call name,t)
  | _ => none

def statementStart : Tokens → Bool
  | ⟨.lc,_⟩ :: _ => false
  | ⟨.word x,_⟩ :: _ => !(FunctionText.recognizes x)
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
