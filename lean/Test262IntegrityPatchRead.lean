import Test262IntegrityPatchRun

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.IntegrityPatch
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open ProxyKeyOrder (names)
open JsProof.Test262.Runtime (Tokens)
open Objects.Properties (Field)

abbrev lexAll := BoundInvocation.lexAll

def field : String → Option Field
  | "value" => some .value
  | "writable" => some .writable
  | "get" => some .getter
  | "set" => some .setter
  | "enumerable" => some .enumerable
  | "configurable" => some .configurable
  | _ => none

def site (symbol name : String) : Reader Site
  | .lb :: .word ref :: .rb :: ts => if ref == symbol then some (.data,ts) else none
  | .dot :: .word k :: ts => if k == name then some (.accessor,ts) else none
  | _ => none

def assertions (log symbol name : String) : Nat → Input → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let rest ← consume [.word "assert",.dot,.word "sameValue",.lp,.word log] ts
    let (which,.dot :: .word attr :: .comma :: tail) ← site symbol name rest | none
    let (v,more) ← BoundInvocation.scalar tail
    return ⟨which,← field attr,v⟩ ::
      (← assertions log symbol name n (← PrototypeGlobals.finish more))

def endObject : Input → Option Input
  | .comma :: .rc :: ts | .rc :: ts => some ts
  | _ => none

def handler (log : String) (ts : Input) : Option Input := do
  let .word arg :: .comma :: .word k :: .comma :: .word d :: .rp :: .lc :: body ←
    consume [.comma,.lc,.word "defineProperty",.colon,.word "function",.lp] ts | none
  guard (names [log,arg,k,d])
  let closing ← consume [.word log,.lb,.word k,.rb,.eq,.word d,.semi,
    .word "return",.word "Reflect",.dot,.word "defineProperty",.lp,.word arg,.comma,
    .word k,.comma,.word d,.rp,.semi,.rc] body
  endObject closing

def accessors (sym : String) (ts : Input) : Option (String × Nat × Input) := do
  let .number value :: .comma :: .word "get" :: .word name :: rest ←
    consume [.lb,.word sym,.rb,.colon] ts | none
  guard (name != "__proto__")
  let .word param :: .rp :: .lc :: .rc :: closing ← consume [.lp,.rp,.lc,.rc,.comma,
    .word "set",.word name,.lp] rest | none
  guard (BoundInvocation.identifier param)
  return (name,value,← endObject closing)

def decode : Input → Option Program
  | .word "var" :: .word sym :: .eq :: .word "Symbol" :: .lp :: .rp :: .semi ::
      .word "var" :: .word log :: .eq :: .lc :: .rc :: .semi ::
      .word "var" :: .word id :: .eq :: .word "new" :: .word "Proxy" :: .lp :: .lc :: ts => do
    guard (names [sym,log,id])
    let (name,value,rest) ← accessors sym ts
    let .rp :: .semi :: .word "Object" :: .dot :: .word action :: tail ← handler log rest | none
    let level ← ProxyKeyOrder.level action
    let body ← consume [.lp,.word id,.rp,.semi] tail
    guard (!body.isEmpty)
    return ⟨⟨Assignments.ascii name,value,level⟩,← assertions log sym name body.length body⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (PrototypeGuards.lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts p} (ok : parse ts = some p) :
    PrototypeGuards.lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IntegrityPatch
