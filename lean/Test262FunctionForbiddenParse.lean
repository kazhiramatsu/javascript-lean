import Test262FunctionForbiddenSyntax

/-!
The helper, caller descriptor conditions, exact getter edit and final
assertion are read using the same primitives as the method profile.
The current function is referenced through its own checked binding.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
namespace Reader
open Classes.Restricted.Read (word eat take flag setup nat key message literal conditional
  revision inlineToken)

def direct (name : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (k,ts) ← key (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "hasOwnProperty",.lp] ts)
  let (expected,ts) ← flag (← take [.rp,.comma] ts)
  return (.direct k expected,← message ts)

def indirect (start : Setup) (binding : String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (descriptor,ts) ← word (← eat (.word "let") ts)
  let ts ← take [.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word start.helper,.comma,literal "caller",.rp,.semi] ts
  let (enabled,ts) ← conditional descriptor ts
  let (change,ts) ← revision (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word start.helper,.comma,literal "caller",.comma] ts)
  let (result,ts) ← word (← take [.rp,.semi,.rc,.word "var"] ts)
  let ts ← take [.eq,.word start.helper,.lp,.rp,.semi] ts
  let (verify,ts) ← conditional descriptor ts
  let (expected,ts) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word result,.comma] ts)
  let ⟨.different,_⟩::ts ← take [.rc,.word "if",.lp,.word result] (← message ts) | none
  let ts ← take [.word start.sentinel,.rp,.lc,.word "assert",.dot,.word "notSameValue",
    .lp,.word result,.comma,.word binding] ts
  let b := Indirect.mk start descriptor result enabled change verify expected
  return (.indirect b,← eat .rc (← message ts))

def tokens (ts : Tokens) : Option (Shape × Tokens) := do
  let ts ← eat (.word "function") ts
  if let some tail := eat .star ts then return (.generator,tail)
  return (.ordinary,ts)

def heading (ts : Tokens) : Option ((String × Shape × Bool) × Tokens) := do
  if let some tail := eat (.word "var") ts then
    let (x,tail) ← word tail
    let tail ← take [.semi,.word x,.eq] tail
    if let some args := take [.lp,.rp] tail then
      let tail ← take [.arrow,.lc] (← inlineToken args)
      return ((x,.arrow,false),tail)
    let (shape,tail) ← tokens tail
    return ((x,shape,false),← take [.lp,.rp,.lc] tail)
  let (shape,ts) ← tokens ts
  let (x,ts) ← word ts
  return ((x,shape,true),← take [.lp,.rp,.lc] ts)

def invocation (name : String) (ts : Tokens) : Option (Suffix × Tokens) := do
  let ts ← take [.word name,.lp,.rp] ts
  if let some tail := eat .semi ts then return (.call,tail)
  let ts ← take [.dot,.word "next",.lp,.rp] ts
  if let some tail := eat .semi ts then return (.next,tail)
  return (.nextValue,← take [.dot,.word "value",.semi] ts)

def source (ts : Tokens) : Option Program := do
  let pre := setup ts
  let (counter,ts) ← word (← eat (.word "var") ((pre.map Prod.snd).getD ts))
  let (initial,ts) ← nat (← eat .eq ts)
  let ((name,shape,declaration),ts) ← heading (← eat .semi ts)
  let (directive,ts) := match ts with
    | ⟨.directive,_⟩::⟨.regular .semi,_⟩::rest => (true,rest)
    | _ => (false,ts)
  let (probe,ts) ← match pre with
    | none => direct name ts
    | some (s,_) => indirect s name ts
  let ts ← eat (.word counter) ts
  let ts ← take [.increment,.semi,.rc] (← inlineToken ts)
  let ts ← if declaration then some ts else eat .semi ts
  let (action,ts) ← invocation name ts
  let (final,ts) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word counter,.comma] ts)
  let [] ← message ts | none
  return ⟨counter,initial,⟨name,shape,declaration,directive⟩,probe,action,final⟩

end Reader

def parse (ts : Tokens) : Option Program := do
  let p ← Reader.source ts
  if p.scoped then some p else none

theorem parsed {ts p} (ok : parse ts = some p) :
    Reader.source ts = some p ∧ p.scoped = true := by
  cases read : Reader.source ts with
  | none => simp [parse,read] at ok
  | some candidate =>
    cases valid : candidate.scoped with
    | false => simp [parse,read,valid] at ok
    | true =>
      have eq : candidate = p := by simpa [parse,read,valid] using ok
      subst p
      exact ⟨rfl,valid⟩
end JsProof.Test262.FunctionRestricted
