import Test262StringSurfaceTerms

/-! Only plain descriptors with all three distinct boolean fields
are accepted. The actual write operand, catch name and loop bindings
are recovered independently of the subsequent observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringSurface.Parser
open Objects
open TypedArrayBrands (Tokens Reader)

def field : Reader (String × Bool)
  | .word k :: .colon :: .word b :: ts => do
    guard (b = "true" ∨ b = "false")
    return ((k,b == "true"),ts)
  | _ => none

def descriptor : Reader Probe
  | .lc :: xs => do
    let (x,.comma :: xs) ← field xs | none
    let (y,.comma :: xs) ← field xs | none
    let (z,tail) ← field xs
    let .rc :: tail := (if let .comma :: rest := tail then rest else tail) | none
    let flags := [x,y,z]
    let w ← flags.lookup "writable"
    let e ← flags.lookup "enumerable"
    let c ← flags.lookup "configurable"
    return (.verifyFlags w e c,tail)
  | _ => none

def trialValue : Reader Trial := fun ts => do
  if let some (s,tail) := body ts then return (.closure s,tail)
  let (d,tail) ← StringCreation.Parser.datum ts
  return (.datum d,tail)

def probe (env : Scope) : Reader Action
  | .word "verifyNotConfigurable" :: .lp :: .word receiverName :: .comma :: .text k ::
      .rp :: .semi :: tail => do
    let (r,key) ← property env receiverName k
    return (.test r (.inspect key .verifyDelete),tail)
  | .word "verifyNotWritable" :: .lp :: .word receiverName :: .comma :: .text k ::
      .comma :: .word "null" :: .comma :: tail => do
    let (r,key) ← property env receiverName k
    let (v,.rp :: .semi :: rest) ← trialValue tail | none
    return (.test r (.inspect key (.verifyWrite v)),rest)
  | .word "verifyProperty" :: .lp :: .word receiverName :: .comma :: .text k ::
      .comma :: tail => do
    guard (kind env receiverName = some .wrapper)
    let (r,key) ← property env receiverName k
    let (flags,.rp :: .semi :: rest) ← descriptor tail | none
    return (.test r (.inspect key flags),rest)
  | _ => none

def deletion (env : Scope) : Reader Action
  | .lp :: .word "delete" :: .word subject :: .dot :: .word k :: .rp ::
      .equal true true :: .word "false" :: xs
  | .word "delete" :: .word subject :: .dot :: .word k ::
      .equal true false :: .word "true" :: xs => do
    let (r,key) ← property env subject (Assignments.ascii k)
    return (.test r (.inspect key .delete),xs)
  | _ => none

def catching (env : Scope) : Reader Action
  | .word "try" :: .lc :: .word "if" :: .lp :: xs => do
    let (a,tail) ← deletion env xs
    let .rc :: .word "catch" :: .lp :: .word err :: .rp :: .lc ::
      .word "if" :: .lp :: .word e1 :: .word "instanceof" :: .word "Test262Error" ::
      .rp :: .word "throw" :: .word e2 :: .semi :: tail ← diagnostic env tail | none
    guard (fresh env err ∧ e1 = err ∧ e2 = err)
    let .word "assert" :: .lp :: .word e3 :: .word "instanceof" :: .word "TypeError" ::
      .rp :: .semi :: .rc :: rest := tail | none
    guard (e3 = err)
    return (a,rest)
  | _ => none

def loop (env : Scope) : Reader (Scope × Action)
  | .word "for" :: .lp :: .word "var" :: .word variableName :: .word "in" :: .word base ::
      .rp :: .lc :: .word "if" :: .lp :: .word memberName :: .equal true false ::
      .text k :: tail => do
    guard (fresh env variableName ∧ variableName = memberName)
    let (r,key) ← property env base k
    let env := (variableName,Binding.loop) :: env
    let .rc :: rest ← diagnostic env tail | none
    return ((env,.test r (.inspect key .hidden)),rest)
  | _ => none

def counting (env : Scope) (counter : String) : Reader (Scope × Action)
  | .word "for" :: .lp :: .word "var" :: .word variableName :: .word "in" :: .word base ::
      .rp :: .lc :: .word "if" :: .lp :: .word memberName :: .equal true false ::
      .text k :: .rp :: .word tick :: .question :: .semi :: .rc :: xs => do
    guard (fresh env variableName ∧ variableName = memberName ∧ counter ≠ variableName ∧ tick = counter)
    let (r,key) ← property env base k
    let .word "if" :: .lp :: .word observed :: .equal true true :: .decimal expected :: rest :=
      xs | none
    guard (counter = observed)
    let env := (variableName,Binding.loop) :: (counter,Binding.loop) :: env
    return ((env,.test r (.inspect key (.count expected))),← diagnostic env rest)
  | _ => none

end JsProof.Test262.StringSurface.Parser
