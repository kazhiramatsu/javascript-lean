import Test262ForwardArgumentsOuter

/-! Assertion probes are pure reads. An if condition may only be a
disjunction of strict inequalities with a single Test262Error throw.
A successful execution therefore has to evaluate every comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardArguments
open BoundInvocation (Input Reader scalar)
open JsProof.Test262.Runtime (Tokens)

def follow : Reader Follow
  | .dot :: .word "length" :: ts => some (.length,ts)
  | .dot :: .word "constructor" :: ts => some (.constructorRef,ts)
  | .lb :: .number n :: .rb :: ts => do guard (n < 64); return (.index n,ts)
  | ts => some (.direct,ts)

def probe (guardIf : Bool) (ts : Input) : Option (Query × Input) := do
  let (ty,xs) := match ts with
    | .word "typeof" :: rest => (true,rest)
    | _ => (false,ts)
  let (b,after) ← ForwardReceiver.observedBase xs
  let (k,more) ← ForwardReceiver.field after
  let (path,tail) ← follow more
  return (⟨guardIf,ty,b,k,path,.scalar .undef⟩,tail)

def reference : Reader Expected
  | .word "Array" :: ts => some (.arrayCtor,ts)
  | ts => do
    let (v,after) ← scalar ts
    return (.scalar v,after)

def same : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,.comma :: more) ← probe false ts | none
    let (v,after) ← reference more
    match after with
    | .rp :: .semi :: rest | .comma :: .str _ :: .rp :: .semi :: rest =>
      return ({ q with expected := v },rest)
    | _ => none
  | _ => none

def assertions : Nat → Input → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,rest) ← same ts
    return q :: (← assertions n rest)

def throwBody : Input → Bool
  | [.rp,.lc,.word "throw",.word "new",.word "Test262Error",.lp,.str _,.rp,.semi,.rc] => true
  | _ => false

def leftSide : Input → Option (Bool × Query)
  | .lp :: ts => do
    let (q,[]) ← probe true ts | none
    return (true,q)
  | ts => do
    let (q,[]) ← probe true ts | none
    return (false,q)

def rightSide (parens : Bool) (ts : Tokens) : Option (Expected × Input) := do
  guard (safeThrow ts)
  let (v,tail) ← reference (ts.map Runtime.Token.lexeme)
  match parens,tail with
  | true,.rp :: rest => return (v,rest)
  | false,rest => return (v,rest)
  | _,_ => none

def guardParts : Nat → Input → Sections → Option (List Query × Sections)
  | n+1,xs,(.different,ts) :: rest => do
    let (parens,q) ← leftSide xs
    let (v,tail) ← rightSide parens ts
    let check := { q with expected := v }
    if tail.isEmpty then
      let (.either,next) :: more := rest | none
      let (others,after) ← guardParts n (next.map Runtime.Token.lexeme) more
      return (check::others,after)
    guard (throwBody tail)
    return ([check],rest)
  | _,_,_ => none

def guards : Nat → Sections → Option (List Query)
  | _,[] => some []
  | n+1,(.start,ts) :: rest => do
    let .lp :: xs := ts.map Runtime.Token.lexeme | none
    let (checks,more) ← guardParts 32 xs rest
    return checks ++ (← guards n more)
  | _,_ => none

theorem require_inequality (xs : Input) (n : Nat) : guardParts n xs [] = none := by
  cases n <;> rfl

end JsProof.Test262.ForwardArguments
