import Test262FieldRead

/-!
The helper call accepts a complete descriptor with required writable,
enumerable and configurable flags and an optional value. Repeated flags,
restore options and implicit user conversions receive no certificate.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def target (ts : Tokens) : Option (Target × Tokens) := do
  let (name,rest) ← word ts
  match rest with
  | ⟨.dot,_⟩ :: ⟨.word "prototype",_⟩ :: tail =>
    guard (classBinding name)
    return (⟨name,true⟩,tail)
  | _ =>
    guard (classBinding name || Realm.available name)
    return (⟨name,false⟩,rest)

private def suffixName (name : String) (ts : Tokens) : Option Tokens := do
  eat (.word name) (← eat .dot ts)

private def nextValue (ts : Tokens) : Option Tokens := do
  suffixName "value" (← eat .rp (← eat .lp (← suffixName "next" ts)))

def access (ts : Tokens) : Option (Expr × Tokens) := do
  let (owner,rest) ← target ts
  if let some dot := eat .dot rest then
    let (name,tail) ← identName dot
    guard (safeWord name)
    if let some args := eat .lp tail then
      guard (!owner.prototype && ordinary (.string (units name)))
      let after ← eat .rp args
      let resume := nextValue after
      let call : Invocation := ⟨owner.name,name,none,.undef⟩
      return (.call call resume.isSome,resume.getD after)
    return (.read ⟨owner,.text (units name)⟩,tail)
  let (label,tail) ← brackets rest
  return (.read ⟨owner,label⟩,tail)

def expr (ts : Tokens) : Option (Expr × Tokens) := do
  if let some result := access ts then return result
  let (v,rest) ← scalar ts
  return (.scalar v,rest)

private def assertionEnd (ts : Tokens) : Option Tokens := do
  match ts with
  | ⟨.comma,_⟩ :: ⟨.text _,_⟩ :: rest => statementEnd (← eat .rp rest)
  | _ => statementEnd (← eat .rp ts)

def assertion (ts : Tokens) : Option (Check × Tokens) := do
  if let some same := suffixName "sameValue" ts then
    let (lhs,ts) ← access (← eat .lp same)
    let (rhs,ts) ← expr (← eat .comma ts)
    return (.same lhs rhs,← assertionEnd ts)
  let ts ← eat .lp ts
  let negative := eat .bang ts
  let ts ← suffixName "prototype" (← eat (.word "Object") (negative.getD ts))
  let ts ← suffixName "call" (← suffixName "hasOwnProperty" ts)
  let (owner,ts) ← target (← eat .lp ts)
  let (key,rest) ← labelArg (← eat .comma ts)
  return (.own ⟨owner,key⟩ negative.isNone,← assertionEnd (← eat .rp rest))

private structure Attrs where
  expected : Option Scalar := none
  enumerable : Option Bool := none
  writable : Bool := false
  configurable : Bool := false

private def attr (a : Attrs) (ts : Tokens) : Option (Attrs × Tokens) := do
  let (name,ts) ← word ts
  let ts ← eat .colon ts
  match name with
  | "value" =>
    guard a.expected.isNone
    let (v,rest) ← scalar ts
    return ({a with expected := some v},rest)
  | "enumerable" =>
    guard a.enumerable.isNone
    let (flag,rest) ← word ts
    guard (flag = "true" ∨ flag = "false")
    return ({a with enumerable := some (flag == "true")},rest)
  | "writable" =>
    guard (!a.writable)
    return ({a with writable := true},← eat (.word "true") ts)
  | "configurable" =>
    guard (!a.configurable)
    return ({a with configurable := true},← eat (.word "true") ts)
  | _ => none

private def attrs (a : Attrs) : Nat → Tokens → Option (Attrs × Tokens)
  | _, ⟨.rc,_⟩ :: rest => some (a,rest)
  | 0, _ => none
  | n+1, ts => do
    let (b,tail) ← attr a ts
    if let some next := eat .comma tail then return ← attrs b n next
    return (b,← eat .rc tail)

def property (ts : Tokens) : Option (Check × Tokens) := do
  let (owner,ts) ← target (← eat .lp ts)
  let (key,ts) ← labelArg (← eat .comma ts)
  let (a,rest) ← attrs {} 4 (← eat .lc (← eat .comma ts))
  guard (a.writable && a.configurable)
  let some e := a.enumerable | none
  return (.property ⟨⟨owner,key⟩,a.expected,e⟩,← statementEnd (← eat .rp rest))

def check : Read Check
  | ⟨.word "assert",_⟩ :: ts => assertion ts
  | ⟨.word "verifyProperty",_⟩ :: ts => property ts
  | _ => none

def checks : Nat → Tokens → Option (List Check)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (c,rest) ← check ts
    return c :: (← checks n rest)

def parse (ts : Tokens) : Option Program := do
  let (s,tail) ← subject ts
  let cs ← checks 64 tail
  guard (cs.any Check.descriptor)
  return ⟨s,cs⟩

theorem parsed_probe {ts p} (ok : parse ts = some p) :
    p.checks.any Check.descriptor = true := by
  rw [parse] at ok
  cases header : subject ts with
  | none => rw [header] at ok; cases ok
  | some pair =>
    obtain ⟨s,tail⟩ := pair
    rw [header] at ok
    change (do let cs ← checks 64 tail
               guard (cs.any Check.descriptor)
               return Program.mk s cs) = some p at ok
    cases parsed : checks 64 tail with
    | none => rw [parsed] at ok; cases ok
    | some cs =>
      rw [parsed] at ok
      change (do guard (cs.any Check.descriptor)
                 return Program.mk s cs) = some p at ok
      cases flag : cs.any Check.descriptor with
      | false => rw [flag] at ok; cases ok
      | true => rw [flag] at ok; cases ok; exact flag
end JsProof.Test262.Classes.Fields
