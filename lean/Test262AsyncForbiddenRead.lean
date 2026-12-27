import Test262AsyncForbiddenSyntax
import ObjectAssignPlan

/-!
Read the whole async Script. Require the restricted token boundaries
after async, before each arrow and before the postfix increment. The
two optional descriptor edits share the ordinary forbidden-extension
reader. Strict directives must have unescaped source spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Classes.Restricted (Method Receiver Setup Probe)
open Classes.Restricted.Read (word take eat inlineToken message nat setup)
open Objects.Assign (bind_some_iff)

def directive : Tokens → Bool × Tokens
  | ⟨.directive,_⟩ :: ⟨.regular .semi,_⟩ :: ts => (true,ts)
  | ts => (false,ts)

def asyncHead (ts : Tokens) : Option Tokens := do
  inlineToken (← eat (.word "async") ts)

def methodHead (ts : Tokens) : Option (Target × Tokens) := do
  let ((form,outer),ts) ← Classes.Restricted.Read.heading ts
  let staticKw := eat (.word "static") ts
  let ts ← asyncHead (staticKw.getD ts)
  let star := eat .star ts
  let (name,ts) ← word (star.getD ts)
  let (explicit,ts) := directive (← take [.lp,.rp,.lc] ts)
  return (.method ⟨form,outer,name,staticKw.isSome,star.isSome,explicit⟩,ts)

def freeHead (ts : Tokens) : Option (Target × Tokens) := do
  if let some ts := eat (.word "var") ts then
    let (name,ts) ← word ts
    let assign := take [.semi,.word name] ts
    let ts ← asyncHead (← eat .eq (assign.getD ts))
    if let some ts := take [.lp,.rp] ts then
      let ts ← take [.arrow,.lc] (← inlineToken ts)
      let (explicit,ts) := directive ts
      return (.free name .arrow false explicit,ts)
    let ts ← eat (.word "function") ts
    let star := eat .star ts
    let t := star.getD ts
    let inner := word t
    let (explicit,ts) := directive (← take [.lp,.rp,.lc] ((inner.map Prod.snd).getD t))
    return (.free name (.expression assign.isSome (inner.map Prod.fst)) star.isSome explicit,ts)
  let ts ← eat (.word "function") (← asyncHead ts)
  let star := eat .star ts
  let (name,ts) ← word (star.getD ts)
  let (explicit,ts) := directive (← take [.lp,.rp,.lc] ts)
  return (.free name .declaration star.isSome explicit,ts)

def heading (ts : Tokens) : Option (Target × Tokens) :=
  match freeHead ts with
  | some x => some x
  | none => methodHead ts

def body (before : Option Setup) (target : Target) (ts : Tokens) :
    Option (Probe × Tokens) :=
  match target,before with
  | .free x ..,none => FunctionRestricted.Reader.direct x ts
  | .free x ..,some s => FunctionRestricted.Reader.indirect s x ts
  | .method m,none => Classes.Restricted.Read.direct m.key ts
  | .method m,some s => Classes.Restricted.Read.indirect s m.key ts

def terminate : Tokens → Option Tokens
  | ⟨.regular .semi,_⟩ :: t => some t
  | t :: ts => if t.line then some (t::ts) else none
  | [] => none

def endDefinition (target : Target) (ts : Tokens) : Option Tokens := do
  match target with
  | .free _ .declaration .. => pure ts
  | .free .. => terminate ts
  | .method m => do
    let t ← eat .rc ts
    if m.form == .declaration then pure t else terminate t

def callee (target : Target) (ts : Tokens) : Option (Option Receiver × Tokens) := do
  let ts ← eat (.word target.outer) ts
  match target with
  | .free .. => pure (none,ts)
  | .method m => do
    let t ← eat .dot ts
    let proto := take [.word "prototype",.dot] t
    let receiver := if proto.isSome then Receiver.prototype else .holder
    pure (some receiver,← eat (.word m.key) (proto.getD t))

def invocation (target : Target) (ts : Tokens) : Option (Invocation × Tokens) := do
  let (r,ts) ← callee target ts
  let ts ← take [.lp,.rp] ts
  let pull := take [.dot,.word "next",.lp,.rp] ts
  return (⟨r,pull.isSome⟩,pull.getD ts)

def callback (counter : String) (ts : Tokens) : Option Nat := do
  let ts ← take [.dot,.word "then",.lp,.lp,.rp] ts
  let ts ← take [.arrow,.lc,.word "assert",.dot,.word "sameValue",.lp,
    .word counter,.comma] (← inlineToken ts)
  let (expected,ts) ← nat ts
  let [] ← take [.rc,.comma,.word "$DONE",.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] (← message ts) | none
  return expected

def source (ts : Tokens) : Option Program := do
  let pre := setup ts
  let (counter,ts) ← word (← eat (.word "var") ((pre.map Prod.snd).getD ts))
  let (initial,ts) ← nat (← eat .eq ts)
  let (target,ts) ← heading (← eat .semi ts)
  let (probe,ts) ← body (pre.map Prod.fst) target ts
  let ts ← eat (.word counter) ts
  let ts ← take [.increment,.semi,.rc] (← inlineToken ts)
  let (call,ts) ← invocation target (← endDefinition target ts)
  let final ← callback counter ts
  return ⟨counter,initial,target,probe,call,final⟩

def parse (ts : Tokens) : Option Program := do
  let p ← source ts
  if p.safe then some p else none

theorem parsed {ts p} (h : parse ts = some p) : source ts = some p ∧ p.safe = true := by
  obtain ⟨q,read,valid⟩ := bind_some_iff.mp h
  change (if q.safe then some q else none) = _ at valid
  split at valid
  · cases valid
    exact ⟨read,by assumption⟩
  · cases valid

end JsProof.Test262.AsyncForbidden
