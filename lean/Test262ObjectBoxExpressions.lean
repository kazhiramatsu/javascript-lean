import Test262ObjectBoxTerms

/-!
Precedence and restricted expression forms. Parenthesized comma arguments
have a separate production and cannot be confused with extra arguments.
Property calls preserve their base. A bare constructor without parentheses
is permitted only when the next token ends the statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take Reader)

def sequenceItems : Nat → Reader (List V)
  | 0,_ => none
  | fuel+1,t => do
    let (v,t) ← literal t
    if let some t := take [.rp] t then return ([v],t)
    let (rest,t) ← sequenceItems fuel (← take [.comma] t)
    return (v::rest,t)

def group (parse : Reader Term) (t : Tokens) : Option (Term × Tokens) := do
  let (a,t) ← parse t
  if let some t := take [.rp] t then return (a,t)
  let .literal v := a | none
  let (rest,t) ← sequenceItems (t.length+1) (← take [.comma] t)
  return (.sequence v rest,t)

def wrap (parse : Reader Term) (mode : Boxing.Mode) (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.rp] t then return (.construct mode (.literal .undef) [],t)
  let (v,t) ← parse t
  if let some t := take [.rp] t then return (.construct mode v [],t)
  let (extra,t) ← literals .rp (t.length+1) (← take [.comma] t)
  return (.construct mode v extra,t)

def special (parse : Reader Term) (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.lp] t then return ← group parse t
  if let some t := take [.word "new",.word "Object"] t then
    if let some t := take [.lp] t then return ← wrap parse .construct t
    guard (take [.semi] t).isSome
    return (.construct .construct (.literal .undef) [],t)
  if let some t := take [.word "Object",.lp] t then return ← wrap parse .call t
  if let some t := take [.word "String",.lp] t then
    let (a,t) ← parse t
    return (.inspect .stringify a,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,
      .word "valueOf",.dot,.word "call",.lp] t then return ← wrap parse .valueOf t
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,
      .word "hasOwnProperty",.dot,.word "call",.lp] t then
    let (a,t) ← parse t
    let ⟨.comma,_⟩::⟨.str k,_⟩::t := t | none
    return (.inspect (.hasOwn (.string k)) a,← take [.rp] t)
  if let some (owner,t) := ctor t then
    if let some t := take [.dot,.word "prototype",.dot,.word "isPrototypeOf",.lp] t then
      let (v,t) ← parse t
      return (.inspect (.inherits owner) v,← take [.rp] t)
  primary t

def access : Reader View
  | ⟨.lb,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::t => some (.lookup (.string s),t)
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t => some (.lookup (Assign.indexKey n),t)
  | ⟨.dot,_⟩::⟨.word "hasOwnProperty",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::t =>
    some (.hasOwn (.string s),t)
  | ⟨.dot,_⟩::⟨.word "valueOf",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.valueOf,t)
  | ⟨.dot,_⟩::⟨.word "toString",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.toString,t)
  | ⟨.dot,_⟩::⟨.word "toLocaleString",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.toLocaleString,t)
  | ⟨.dot,_⟩::⟨.word "valueOf",_⟩::t => some (.method,t)
  | ⟨.dot,_⟩::⟨.word "constructor",_⟩::t => some (.constructor,t)
  | ⟨.dot,_⟩::⟨.word "prototype",_⟩::t => some (.prototype,t)
  | ⟨.dot,_⟩::⟨.word "length",_⟩::t => some (.lookup Assign.lengthKey,t)
  | ⟨.lp,_⟩::⟨.rp,_⟩::t => some (.invoke,t)
  | _ => none

def suffix : Nat → Term → Reader Term
  | 0,_,_ => none
  | fuel+1,v,t => do
    if let some (op,t) := access t then return ← suffix fuel (.inspect op v) t
    return (v,t)

def unary (parse : Reader Term) : Nat → Reader Term
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.bang] t then
      let (a,t) ← unary parse fuel t
      return (.inspect .negate a,t)
    if let some t := take [.word "typeof"] t then
      let (a,t) ← unary parse fuel t
      if let .binding x := a then return (.unboundType x,t)
      return (.inspect .typeOf a,t)
    -- Numeric negation and void have lower precedence than property access.
    -- A postfix on these literal forms needs explicit parentheses.
    if (take [.minus] t).isSome || (take [.word "void"] t).isSome then return ← special parse t
    let (a,t) ← special parse t
    suffix 9 a t

def product (parse : Reader Term) (t : Tokens) : Option (Term × Tokens) := do
  let (a,t) ← unary parse 8 t
  if let some t := take [.star] t then
    let (b,t) ← unary parse 8 t
    return (.combine .times a b,t)
  return (a,t)

def sums (parse : Reader Term) : Nat → Term → Reader Term
  | 0,_,_ => none
  | fuel+1,x,t => do
    if let some t := take [.plus] t then
      let (y,t) ← product parse t
      return ← sums parse fuel (.combine .plus x y) t
    return (x,t)

def sum (parse : Reader Term) (t : Tokens) : Option (Term × Tokens) := do
  let (v,t) ← product parse t
  sums parse 8 v t

def comparison (parse : Reader Term) (t : Tokens) : Option (Term × Tokens) := do
  let (a,t) ← sum parse t
  if let some t := take [.word "instanceof"] t then
    let (b,t) ← ctor t
    return (.inspect (.instanceOf b) a,t)
  if let some t := take [.word "=="] t then
    let (b,t) ← sum parse t
    return (.combine .loose a b,t)
  if let some t := take [.same] t then
    let (b,t) ← sum parse t
    return (.combine .strict a b,t)
  return (a,t)

def expression : Nat → Reader Term
  | 0,_ => none
  | fuel+1,t => do
    let (a,t) ← comparison (expression fuel) t
    if let some t := take [.both] t then
      let (b,t) ← comparison (expression fuel) t
      return (.combine .and a b,t)
    return (a,t)
end Read
end JsProof.Test262.ObjectBox
