import Test262FunctionInstanceTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.FunctionInstance
open BoundInvocation (Input Reader)
open JsProof.Test262.Runtime (Tokens)

def outcome : String → Option Expected
  | "true" => some (.flag true)
  | "false" => some (.flag false)
  | _ => none

def exception : String → Option Expected
  | "Test262Error" => some .thrown
  | "TypeError" => some .typeError
  | _ => none

def event : Reader Event
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (e,.comma :: .word expected :: rest) ← expression ts | none
    return (.test e (← outcome expected),← FunctionGate.finalCall rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    if let .word "function" :: _ := ts then none
    let (e,.semi :: .rc :: rest) ← expression ts | none
    return (.test e (← exception name),← FunctionGate.finalCall rest)
  | ts => do
    let (a,rest) ← instruction ts
    return (.setup a,rest)

def events : Nat → Input → Option (List Event)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (e,rest) ← event ts
    return e :: (← events n rest)

def names (p : Program) : List String :=
  p.events.filterMap fun e => match e with
    | .setup (.declare name _) => some name
    | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (FunctionGate.safeThrow ts)
  let p : Program := ⟨← events 64 (ts.map Runtime.Token.lexeme)⟩
  guard (BoundInvocation.distinct (names p))
  return p

theorem scoped_names {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    FunctionGate.safeThrow ts = true ∧ BoundInvocation.distinct (names p) = true := by
  unfold parse at ok
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨safe,valid⟩

def lexAll := FunctionGate.lexAll

end JsProof.Test262.FunctionInstance
