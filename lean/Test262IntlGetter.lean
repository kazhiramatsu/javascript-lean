import Test262IntlGetterVerified

/-!
Recognize the getter binding, each use and the propertyHelper arguments.
The guard on a locally bound descriptor may use truthiness or the single
punctuator !==. A split punctuator does not tokenize as strict inequality.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGetter
open Objects
open GeneratorMeta (ascii str key num V)
open IntrinsicOwn (HasSlot Reads Fresh Part getOwnDescriptor)
open ProtoRealm.Read (take word Reader)

abbrev Tokens := Runtime.Tokens

def scan : Nat → Bool → Runtime.Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::cs => do
    return ⟨.word "!==",line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    let (part,cs) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after cs)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Intl getter token"

namespace Read
def declaration (ts : Tokens) : Option (Form × Tokens) := do
  if let some t := take [.word "var",.word "desc"] ts then return (.variable,t)
  if let some t := take [.word "const",.word "getter"] ts then return (.getter,t)
  return (.descriptor,← take [.word "const",.word "propdesc"] ts)

def lastBlock (ts : Tokens) : Option Tokens := do
  let ⟨.rc,_⟩ :: rest := ts.reverse | none
  return rest.reverse

def after (form : Form) (ts : Tokens) : Option (Form × Tokens) := do
  if form = .getter then return (.getter,← take [.dot,.word "get",.semi] ts)
  let t ← take [.semi] ts
  if form = .variable then return (.variable,t)
  if let some u := take [.word "if",.lp,.word "propdesc"] t then
    let s ← lastBlock u
    if let some v := take [.rp,.lc] s then return (.ifDescriptor,v)
    let v ← take [.word "!==",.word "undefined",.rp,.lc,.word "const",
      .word "getter",.eq,.word "propdesc",.dot,.word "get",.semi] s
    return (.ifGetter,v)
  return (.descriptor,t)

def assertion := IntrinsicVerify.Read.assertion

def accessor (family property binding : String) (ts : Tokens) : Option Test := do
  let t ← take (assertion ++ [.word binding,.dot,.word "set",.comma,.word "undefined",.rp,.semi]) ts
  let t ← take (assertion ++ [.word "typeof",.word binding,.dot,.word "get",.comma,
    .str (ascii "function"),.rp,.semi]) t
  let t ← take [.word "verifyProperty",.lp,.word "Intl",.dot,.word family,.dot,
    .word "prototype",.comma,.str (ascii property),.comma,.lc,
    .word "enumerable",.colon,.word "false",.comma,
    .word "configurable",.colon,.word "true"] t
  let t := (take [.comma] t).getD t
  let [] ← take [.rc,.rp,.semi] t | none
  return .accessor

def metadata (target : IntrinsicVerify.Target) (ts : Tokens) : Option Test := do
  let t ← take ([.word "verifyProperty",.lp] ++ target.tokens ++ [.comma]) ts
  let (name,t) ← IntrinsicOwn.Read.ascii t
  let f ← match name with
    | "name" => some Field.name
    | "length" => some Field.length
    | _ => none
  let t ← take [.comma,.lc] t
  let ⟨.literal v,false,false,true⟩ ← IntrinsicVerify.Read.fields target 5 {} t | none
  return .metadata f v

def test (family property : String) (form : Form) (t : Tokens) : Option Test := do
  match form with
  | .variable =>
    if let some x := accessor family property "desc" t then return x
    metadata (.path (.field "desc" "get")) t
  | .getter | .ifGetter => metadata (.path (.global "getter")) t
  | .descriptor | .ifDescriptor => accessor family property "propdesc" t
end Read

def parse (ts : Tokens) : Option Program := do
  let (form,t) ← Read.declaration ts
  let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "Intl",.dot] t
  let (family,t) ← word t
  let (property,t) ← IntrinsicOwn.Read.ascii (← take [.dot,.word "prototype",.comma] t)
  let (form,t) ← Read.after form (← take [.rp] t)
  return ⟨family,property,form,← Read.test family property form t⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.IntlGetter
