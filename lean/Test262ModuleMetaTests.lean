import Test262ModuleMetaScript

/-!
An unsupported expression in a throws assertion cannot establish success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open Values

open JsProof.Test262.Runtime hiding Datum
open ModuleLive
namespace Parse
open ModuleLive.Parse (Reader binding literal terminate closeAssertion)

def openEval : Reader Bool
  | ⟨.word "eval",_⟩ :: ⟨.lp,_⟩ :: rest => some (true,rest)
  | ⟨.lp,_⟩ :: ⟨.number 0,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "eval",_⟩ ::
      ⟨.rp,_⟩ :: ⟨.lp,_⟩ :: rest => some (false,rest)
  | _ => none

def attempted (ts : Tokens) : Option (Attempt × Tokens) := do
  if let some (direct,⟨.str code,_⟩ :: ⟨.rp,_⟩ :: rest) := openEval ts then
    return (.runEval direct code,rest)
  let (op,tail) := match ts with
    | ⟨.word "new",_⟩ :: rest => (Attempt.construct,rest)
    | _ => (.call,ts)
  let ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest ← currentTokens tail | none
  return (op,rest)

def thrown : Reader Test
  | ⟨.word ex,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ :: ⟨.lp,_⟩ ::
      ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (ex == "SyntaxError" || ex == "TypeError")
    let e ← Runtime.errorName ex
    let (op,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: tail) ← attempted ts | none
    return (.throws e op,← closeAssertion tail)
  | _ => none

def assertion : Reader Test
  | ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: ⟨.lp,_⟩ :: ts => do
    if key == "throws" then return ← thrown ts
    guard (key == "sameValue" || key == "notSameValue")
    let (lhs,⟨.comma,_⟩ :: more) ← term ts | none
    let (rhs,tail) ← term more
    return (.equal (key == "sameValue") lhs rhs,← closeAssertion tail)
  | _ => none

def mutation (ts : Tokens) : Option (Change × Tokens) := do
  let (op,rest) ← method ts
  if op == "setPrototypeOf" then
    let ⟨.comma,_⟩ :: more := rest | none
    if let ⟨.word "null",_⟩ :: ⟨.rp,_⟩ :: tail := more then
      return (.setPrototype none,← terminate tail)
    let (x,⟨.rp,_⟩ :: tail) ← binding more | none
    guard (!reserved x)
    return (.setPrototype (some x),← terminate tail)
  let ⟨.rp,_⟩ :: tail := rest | none
  let modif ← match op with
    | "preventExtensions" => some Change.prevent
    | "seal" => some .seal
    | "freeze" => some .freeze
    | _ => none
  return (modif,← terminate tail)

end Parse

end JsProof.Test262.ModuleMeta
