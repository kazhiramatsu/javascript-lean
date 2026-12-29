import Test262WrapperBindingsRun

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.WrapperBindings
open BoundInvocation (Reader Input)
open JsProof.Test262.Runtime (Tokens)
open WrapperInheritance (Wrapper)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := BoundInvocation.lexAll

def argument : Reader Argument
  | .word "new" :: .word "Object" :: .lp :: .rp :: .rp :: rest => some (.plain,rest)
  | ts => do
    let (n,rest) ← WrapperInheritance.argument ts
    return (.literal n,rest)

def sameValue (id holder : String) : Reader Query
  | .word "typeof" :: ts => do
    let .str ty :: rest ← consume [.word id,.dot,.word "constructor",.dot,
      .word "prototype",.comma] ts | none
    return (.tag ty,← finish rest)
  | .word name :: .dot :: .word "prototype" :: ts => do
    guard (name == holder)
    let rest ← consume [.comma,.word id,.dot,.word "constructor",.dot,
      .word "prototype"] ts
    return (.samePrototype,← finish rest)
  | ts => do
    let (v,rest) ← BoundInvocation.scalar (← consume [.word id,.dot,.word "valueOf",
      .lp,.rp,.comma] ts)
    return (.value v,← finish rest)

def observe (id holder : String) : Reader Query
  | .lp :: ts => do
    let rest ← consume [.word holder,.dot,.word "prototype",.dot,
      .word "isPrototypeOf",.lp,.word id,.rp] ts
    return (.parent,← finish rest)
  | .dot :: .word "sameValue" :: .lp :: ts => sameValue id holder ts
  | _ => none

def command : Reader Command
  | .word "var" :: .word id :: .eq :: .word "new" :: .word holder :: .lp :: ts => do
    guard (NumberSurface.localName id && id != "Boolean")
    let w ← WrapperInheritance.wrapper holder
    let (a,.semi :: .word "assert" :: rest) ← argument ts | none
    guard (Argument.allowed w a)
    let (q,tail) ← observe id holder rest
    return (⟨id,w,a,q⟩,tail)
  | _ => none

def commands : Nat → Input → Option Program
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (c,rest) ← command ts
    return c :: (← commands n rest)

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  commands ts.length (ts.map Runtime.Token.lexeme)

theorem consumed {fuel : Nat} {ts : Input} {c : Command} {cs : Program}
    (ok : commands (fuel+1) ts = some (c::cs)) :
    ∃ rest, command ts = some (c,rest) ∧ commands fuel rest = some cs := by
  cases ts with
  | nil => cases ok
  | cons x xs =>
    rw [commands] at ok
    case x_2 => exact fun impossible => nomatch impossible
    obtain ⟨⟨d,rest⟩,eq,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨tail,found,result⟩ := Objects.Assign.bind_some_iff.mp ok
    cases result
    exact ⟨rest,eq,found⟩

end JsProof.Test262.WrapperBindings
