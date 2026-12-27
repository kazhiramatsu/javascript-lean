import Test262AsyncPromiseInputsProbe

/-!
The complete consumer, observer branch and host continuation are read before the final resolver calls. A pending client requires its independent host chain. A different harness helper setting is always rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (variableId take sameLine Scope)

inductive Arm where
  | checks (tests : List Assertion) (direct : Bool)
  | alternative (other : Alternative)

def params : Reader (Option String) := fun ts => do
  let ordinary := take [.word "function"] ts
  let (names,tail) ← PromiseMethod.formals (← take [.lp] (ordinary.getD ts))
  guard (names.length ≤ 1)
  if ordinary.isSome then return (names.head?,← take [.lc] tail)
  guard (sameLine tail)
  return (names.head?,← take [.arrow,.lc] tail)

def arm (t : Target) : Reader Arm := fun ts => do
  let (arg,tail) ← params ts
  let scope := {t.scope with callback := true,argument := arg}
  if let some rest := take [.word "throw"] tail then
    guard (sameLine rest)
    let (.testError,tail) ← PromiseMethod.expr scope rest | none
    return (.alternative .throws,← take [.semi,.rc] tail)
  if let some (msg,rest) := errorReport tail then
    return (.alternative (.complain msg),← take [.rc] rest)
  let some name := arg | none
  if (take [.word "if"] tail).isSome then
    let (tests,rest) ← directBody 32 scope name tail
    return (.checks tests true,rest)
  let (tests,rest) ← PromiseMethod.block (assertion scope name t.save) 32 tail
  guard (!tests.isEmpty)
  return (.checks tests false,rest)

def pair : Arm → Arm → Option Client
  | .checks tests direct,.alternative other => some (.inspect false tests other direct)
  | .alternative other,.checks tests direct => some (.inspect true tests other direct)
  | .alternative .throws,.alternative .throws => some .pending
  | _,_ => none

def host := take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp]

def readClient (t : Target) : Reader Client := fun ts => do
  let (first,tail) ← arm t (← take [.dot,.word "then",.lp] ts)
  let (second,tail) ← if let some rest := take [.comma] tail then arm t rest
                     else some (.alternative .absent,tail)
  let client ← pair first second
  let tail ← take [.rp] tail
  if client.direct then return (client,← take [.semi] tail)
  let rest ← take [.semi] (← host tail)
  if let .pending := client then
    let rest ← take [.word "Promise",.dot,.word "resolve",.lp,.rp,.dot,.word "then",
      .lp,.rp,.dot,.word "then",.lp,.rp] rest
    return (client,← take [.semi] (← host rest))
  return (client,rest)

def Client.helper : Client → Bool
  | .pending => false
  | .inspect _ tests _ _ => tests.any fun a => match a.probe with
    | .settled _ => true
    | _ => false

def readFile : Reader File := fun ts => do
  let (t,tail) ← readTarget ts
  let (client,tail) ← readClient t tail
  let (later,rest) ← commands 16 t.input tail
  return (⟨t.input.setup,t.op,t.source,t.save,client,later,client.helper⟩,rest)

def parse (helpers : Bool) (ts : Tokens) : Option File := do
  let (f,[]) ← readFile ts | none
  guard (f.helper == helpers)
  return f

theorem parse_iff {helpers : Bool} {ts : Tokens} {f : File} :
    parse helpers ts = some f ↔ readFile ts = some (f,[]) ∧ f.helper = helpers := by
  unfold parse
  constructor
  · intro ok
    obtain ⟨⟨_,rest⟩,read,ok⟩ := Async.bind_some ok
    cases rest with
    | cons _ _ => cases ok
    | nil =>
      obtain ⟨checked,ok⟩ := AsyncPromiseIter.guardSome ok
      cases ok
      exact ⟨read,beq_iff_eq.mp checked⟩
  · rintro ⟨read,rfl⟩
    rw [read]
    change (guard (f.helper == f.helper) >>= fun _ => some f) = some f
    cases f.helper <;> rfl

end JsProof.Test262.AsyncPromiseInputs
