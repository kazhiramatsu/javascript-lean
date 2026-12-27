import Test262AsyncThenableChecks

/-!
Only the selected branch can run the source assertions. An omitted
rejection handler is allowed with a subsequent two-sided $DONE pair.
A complaint handler and a direct success report are distinct forms.
Parsing consumes every token and distinguishes the helper profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open AsyncPromiseIter (take)

inductive Handler where
  | complain (message : Values.Text)
  | observe (checks : List Check) (done : Bool)

def safeArgs (s : Scope) : List String → Bool
  | [] => true
  | [x] =>
    ["resolution","x","aggregate","settleds","error","val","value"].contains x &&
      (s.find x).isNone
  | _ => false

def handler (s : Scope) : Reader Handler := fun ts => do
  let ((args,.block),ts) ← closure ts | none
  guard (safeArgs s args)
  if let some (msg,rest) := reportedError ts then
    return (.complain msg,← take [.rc] rest)
  let (xs,ts) ← checks s args 13 ts
  if let some rest := take [.word "$DONE",.lp,.rp,.semi,.rc] ts then
    return (.observe xs true,rest)
  guard (!xs.isEmpty)
  return (.observe xs false,← take [.rc] ts)

def select : Handler → Option Handler → Option Client
  | .observe checks false,none => some ⟨false,true,none,checks⟩
  | .observe checks done,some (.complain msg) => some ⟨false,!done,some msg,checks⟩
  | .complain msg,some (.observe checks done) => some ⟨true,!done,some msg,checks⟩
  | _,_ => none

def client (s : Scope) : Reader Client := fun ts => do
  let (first,ts) ← handler s ts
  let (second,ts) ← if let some rest := take [.comma] ts then do
      let (h,rest) ← handler s rest
      pure (some h,rest)
    else pure (none,ts)
  let c ← select first second
  let ts ← take [.rp] ts
  if c.chained then
    return (c,← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts)
  return (c,← take [.semi] ts)

def parse (helpers : Bool) (ts : Tokens) : Option File := do
  let (p,ts) ← prefixCall ts
  let (c,[]) ← client p.scope ts | none
  let f := p.finish c
  guard (f.helper == helpers)
  return f

theorem parsed {helpers : Bool} {ts : Tokens} {f : File} (ok : parse helpers ts = some f) :
    ∃ p rest c, prefixCall ts = some (p,rest) ∧ client p.scope rest = some (c,[]) ∧
    f = p.finish c ∧ f.helper = helpers := by
  unfold parse at ok
  obtain ⟨⟨p,rest⟩,first,ok⟩ := Async.bind_some ok
  obtain ⟨⟨c,left⟩,last,ok⟩ := Async.bind_some ok
  cases left with
  | cons _ _ => cases ok
  | nil =>
    obtain ⟨valid,ok⟩ := AsyncPromiseIter.guardSome ok
    cases ok
    exact ⟨p,rest,c,first,last,rfl,beq_iff_eq.mp valid⟩

end JsProof.Test262.AsyncThenable
