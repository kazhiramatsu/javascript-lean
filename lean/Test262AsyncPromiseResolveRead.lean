import Test262AsyncPromiseResolveWatch

/-!
Read the entire assigned call and assertion in their actual position. Resolver polarity is positional. An external call must name an escaped function from the executor. The helper mode is fixed by the trusted harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod (Scope Call take)

def readAssertion (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let tail ← take [.word "assert",.dot,.word "sameValue",.lp,.word "returnValue",.comma] ts
  let (.literal expected,more) ← PromiseMethod.literal tail | none
  return (expected,← PromiseMethod.message more)

def readInvoke (s : Scope) : Reader (String × PromiseMethod.Expr) := fun ts => do
  let (x,ts) ← PromiseMethod.variableId ts
  let (arg,rest) ← PromiseMethod.argument s (← take [.lp] ts)
  guard (argumentExpr arg)
  return ((x,arg),← take [.semi] rest)

def readSaved (s : Scope) (save : List Call) : Reader (String × PromiseMethod.Expr) := fun ts => do
  let ((x,arg),tail) ← readInvoke s ts
  guard (save.any fun c => match c with | .save name _ => x == name | _ => false)
  return ((x,arg),tail)

def escapes : List Call → Bool
  | [.save name _] => name == "resolve" || name == "reject"
  | [.save x _,.save y _] =>
    (x == "resolve" && y == "reject") || (x == "reject" && y == "resolve")
  | _ => false

def deferred (frame outer : Scope) (name : String) : Reader Entry := fun ts => do
  let (save,tail) ← PromiseMethod.block (PromiseMethod.readCall frame) 3 ts
  guard (escapes save)
  let ts ← take [.rp,.semi] tail
  let edit := custom outer ts
  let (watch,rest) ← reader outer name ((edit.map Prod.snd).getD ts)
  guard watch.lateWarning.isNone
  let prior := readSaved outer save rest
  let tail ← take [.word "returnValue",.eq] ((prior.map Prod.snd).getD rest)
  let ((saved,x),tail) ← readSaved outer save tail
  let (expected,last) ← readAssertion tail
  let timing := Timing.deferred save (edit.map Prod.fst) (prior.map Prod.fst) saved x
  return (.assigned name timing expected watch,last)

def readTarget (s : Scope) : Reader Entry := fun ts => do
  guard (s.free "returnValue")
  let (name,tail) ← PromiseMethod.variableId (← take [.word "var"] ts)
  guard ((name == "p" || name == "promise") && !s.globals.contains name)
  let (params,tail) ← PromiseMethod.formals (← take [.eq,.word "new",.word "Promise",.lp,
    .word "function",.lp] tail)
  let frame := {s with blocked := params}
  let outer := {s with globals := name :: s.globals}
  let tail ← take [.lc] tail
  let some more := take [.word "returnValue",.eq] tail | deferred frame outer name tail
  guard (frame.free "returnValue")
  let ((callee,x),tail) ← readInvoke frame more
  guard (params.contains callee)
  let request : Request := ⟨params.tail.head? == some callee,x⟩
  let (expected,rest) ← readAssertion (← take [.rc,.rp,.semi] tail)
  let changed := late outer rest
  let (watch,rest) ← reader outer name (changed.getD rest)
  guard (watch.lateWarning.isSome == changed.isSome)
  return (.assigned name (.immediate request changed.isSome) expected watch,rest)

def readFile : Reader File := fun ts => do
  let ((s,ops),ts) ← declarations 16 {} ts
  if let some (entry,rest) := named s ts then return (⟨ops,false,entry⟩,rest)
  let changed := custom s ts
  let poison := readSpecies s ts
  let setup := if let some (body,_) := changed then
    ops ++ [.overrideThen "thenable" body] else ops
  let (entry,rest) ← readTarget s (poison.getD ((changed.map Prod.snd).getD ts))
  return (⟨setup,poison.isSome,entry⟩,rest)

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

end JsProof.Test262.AsyncPromiseResolve
