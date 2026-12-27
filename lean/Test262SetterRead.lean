import Test262SetterSyntax

/-! The sole nonempty setter form stores its one argument in an outer
binding. Only direct search arguments can observe eval or Number as
inert function references. No call syntax is offered for those names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.SetterScripts
open Objects
abbrev Tokens := AccessorScripts.Tokens
abbrev Reader := AccessorScripts.Reader

namespace Parser

private def key : Reader Key
  | .decimal i :: xs => do
    guard (i ≤ 2^53)
    return (Assign.indexKey i,xs)
  | .text units :: xs => do
    guard (SearchScripts.protectedKey units)
    return (.string units,xs)
  | _ => none

private def close : Reader Bool
  | .rc :: .rp :: .semi :: tail => some (false,tail)
  | .comma :: .word "configurable" :: .colon :: .word value :: .rc :: .rp :: .semi :: tail => do
    guard (value == "true" || value == "false")
    return (value == "true",tail)
  | _ => none

private def accessor : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word target :: .comma :: xs => do
    guard (AccessorScripts.localName target)
    let (k,.comma :: .lc :: .word "get" :: .colon :: .word "function" :: .lp :: .rp ::
      .lc :: .word "return" :: .word captured :: .semi :: .rc :: .comma ::
      .word "set" :: .colon :: .word "function" :: .lp :: .word arg :: .rp :: .lc ::
      .word dst :: .gt :: .word repeated :: .semi :: .rc :: rest) ← key xs | none
    guard (AccessorScripts.localName captured && AccessorScripts.localName arg &&
      AccessorScripts.localName dst && arg == repeated && arg != dst)
    let (config,tail) ← close rest
    return (.define ⟨target,k,captured,arg,dst,config⟩,tail)
  | _ => none

private def hookBody : Reader SearchEffects.Program
  | .word "function" :: .lp :: .rp :: .lc :: .word name :: .gt :: .word flag :: .semi ::
      .word "return" :: xs => do
    guard (AccessorScripts.localName name && (flag == "true" || flag == "false"))
    let (v,.semi :: .rc :: tail) ← SearchScripts.Parser.scalar xs | none
    return (⟨[.assign name (.scalar (.constant (.flag (flag == "true"))))],.normal (.scalar v)⟩,tail)
  | xs => SearchEffects.Parser.function xs

private def method : Reader Statement
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj :: .comma ::
      .text name :: .comma :: .lc :: .word "value" :: .colon :: xs => do
    guard (AccessorScripts.localName obj)
    let kind ← if name == Assignments.ascii "toString" then pure SearchEffects.HookName.stringify
      else if name == Assignments.ascii "valueOf" then pure .valueOf
      else none
    let (body,.rc :: .rp :: .semi :: tail) ← hookBody xs | none
    return (.method ⟨obj,kind,body⟩,tail)
  | _ => none

private def builtin : Reader Intrinsic
  | .word "Number" :: xs => some (.number,xs)
  | .word "eval" :: xs => some (.evaluator,xs)
  | _ => none

private def expose : Reader Statement
  | .word id :: .lb :: xs => do
    guard (AccessorScripts.localName id)
    let (k,.rb :: .gt :: rest) ← key xs | none
    guard (k != Assign.lengthKey)
    let (b,.semi :: tail) ← builtin rest | none
    return (.expose id k b,tail)
  | _ => none

private def input (xs : Tokens) : Option (SearchEffects.Input × Tokens) := do
  if let some (b,tail) := builtin xs then return (.basic (.basic (.name b.name)),tail)
  if let .lb :: rest := xs then
    if let some (b,.rb :: tail) := builtin rest then return (.basic (.array [some (.name b.name)]),tail)
  AccessorScripts.Parser.input xs

private def call (xs : Tokens) : Option (SearchEffects.Call × Tokens) := do
  let (holder,.dot :: .word name :: rest) ← input xs | none
  let m ← SearchScripts.Parser.method name
  match rest with
  | .lp :: xs => do
    let (args,tail) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,holder,none,args⟩,tail)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,tail) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,holder,some receiver,args⟩,tail)
  | _ => none

private def observe : Reader Statement
  | .word "assert" :: .dot :: .word test :: .lp :: xs => do
    guard (test == "sameValue" || test == "notSameValue")
    let negative := test == "notSameValue"
    if let .word "Array" :: .lb :: more := xs then
      let (k,.rb :: .comma :: rest) ← key more | none
      guard (k != Assign.lengthKey)
      let (v,tail) ← SearchScripts.Parser.scalar rest
      return (.readArray k negative v,← AccessorScripts.Parser.endAssertion tail)
    let (c,.comma :: rest) ← call xs | none
    let (v,tail) ← SearchScripts.Parser.scalar rest
    return (.search c negative v,← AccessorScripts.Parser.endAssertion tail)
  | _ => none

private def lift : CallbackScripts.Statement → Statement
  | .bind fresh name (.call c) => .observe c (.bind fresh name)
  | .truth (.call c) => .observe c .check
  | .same neg (.call c) (.input (.basic (.basic (.scalar v)))) => .observe c (.same neg v)
  | .same neg (.call c) (.input (.item (.term (.scalar v)))) => .observe c (.same neg v)
  | .throws kind c => .observe c (.throws kind)
  | .skip c => .observe c .discard
  | s => .ordinary s

def statement (xs : Tokens) : Option (Statement × Tokens) := do
  if let some pair := accessor xs then return pair
  if let some pair := method xs then return pair
  if let some pair := expose xs then return pair
  if let some pair := observe xs then return pair
  let (s,tail) ← AccessorScripts.Parser.statement xs
  return (lift s,tail)

private def statements (declared : Bool) : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, .word "var" :: .word "Con" :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .rc :: .semi :: xs => do
    guard (!declared)
    statements true fuel xs
  | fuel+1, .word "Con" :: .dot :: .word "prototype" :: .gt :: .word id :: .semi :: xs => do
    guard (declared && AccessorScripts.localName id)
    return .ordinary (.setPrototype id) :: (← statements declared fuel xs)
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements declared fuel tail)

def all (ts : Lex.Tokens) := statements false ts.length (ts.map Lex.Token.kind)

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  let ss ← Parser.all ts
  guard (admitted ss)
  return ss

theorem admissible {ts : Lex.Tokens} {ss : List Statement} (parsed : parse ts = some ss) :
    admitted ss = true := by
  unfold parse at parsed
  obtain ⟨items,_,rest⟩ := Assign.bind_some_iff.mp parsed
  cases hit : admitted items with
  | false => rw [hit] at rest; cases rest
  | true =>
    rw [hit] at rest
    cases rest
    exact hit

end JsProof.Test262.SetterScripts
