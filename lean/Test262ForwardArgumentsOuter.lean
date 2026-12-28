import Test262ForwardArgumentsExpr

/-! Wrappers have no formal parameters. Initial arguments objects
are visible unmodified. A factory may explicitly return only the
object initialized in its own scope. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments
open BoundInvocation (Input Reader)

def returned : Option String → Input → Option Input
  | none,.rc :: ts => some ts
  | some x,.word "return" :: .word y :: .semi :: .rc :: ts => do
    guard (decide (x = y))
    return ts
  | _,_ => none

def factory (name : String) (ts : Input) : Option ((Outer × Site) × Input) := do
  let (localName,after) ← emptyObject ts
  let (operation,more) ← site after
  let .word "var" :: .word out :: .eq :: .word "new" :: .word ctor :: .lp :: args ←
    returned localName more | none
  guard (name == ctor)
  let (values,.semi :: rest) ← argumentsOf args | none
  return ((.construct name out values localName,operation),rest)

def anonymous (ts : Input) : Option ((Outer × Site) × Input) := do
  let (op,.rc :: .rp :: .lp :: tail) ← site ts | none
  let (args,.semi :: more) ← argumentsOf tail | none
  return ((.iife args,op),more)

def application : Reader (Outer × Site)
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: xs => factory x xs
  | .lp :: .word "function" :: .lp :: .rp :: .lc :: xs => anonymous xs
  | ts => do
    let (op,tail) ← site ts
    return ((.direct,op),tail)

theorem returned_name {x y : String} {xs ys : Input}
    (ok : returned (some x) (.word "return" :: .word y :: .semi :: .rc :: xs) = some ys) :
    x = y ∧ xs = ys := by
  obtain ⟨same,eq⟩ := DescriptorScripts.guard_then.mp ok
  cases eq
  exact ⟨of_decide_eq_true same,rfl⟩

end JsProof.Test262.ForwardArguments
