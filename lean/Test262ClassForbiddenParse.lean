import Test262ClassForbiddenRead

/-!
One checked definition, method selection, optional generator resumption,
and final counter comparison. All names are bound within this source.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

namespace Read

def heading (ts : Tokens) : Option ((Form × String) × Tokens) := do
  if let some tail := eat (.word "class") ts then
    let (name,tail) ← word tail
    return ((.declaration,name),← eat .lc tail)
  let (name,ts) ← word (← eat (.word "var") ts)
  let ts ← eat .eq ts
  if let some tail := take [.word "class",.lc] ts then return ((.expression,name),tail)
  return ((.object,name),← eat .lc ts)

def method (ts : Tokens) : Option (Method × Tokens) := do
  let ((form,owner),ts) ← heading ts
  let staticToken := eat (.word "static") ts
  let gen := eat .star (staticToken.getD ts)
  let (name,ts) ← word (gen.getD (staticToken.getD ts))
  let ts ← take [.lp,.rp,.lc] ts
  let (strictBody,ts) := match ts with
    | ⟨.directive,_⟩::⟨.regular .semi,_⟩::rest => (true,rest)
    | _ => (false,ts)
  return (⟨form,owner,name,staticToken.isSome,gen.isSome,strictBody⟩,ts)

def invocation (m : Method) (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← take [.word m.owner,.dot] ts
  let proto := take [.word "prototype",.dot] ts
  let receiver := if proto.isSome then Receiver.prototype else .holder
  let ts ← take [.word m.key,.lp,.rp] (proto.getD ts)
  if let some tail := eat .semi ts then return (⟨receiver,.call⟩,tail)
  let ts ← take [.dot,.word "next",.lp,.rp] ts
  if let some tail := eat .semi ts then return (⟨receiver,.next⟩,tail)
  return (⟨receiver,.nextValue⟩,← take [.dot,.word "value",.semi] ts)

def source (ts : Tokens) : Option Program := do
  let pre := setup ts
  let (counter,ts) ← word (← eat (.word "var") ((pre.map Prod.snd).getD ts))
  let (initial,ts) ← nat (← eat .eq ts)
  let (m,ts) ← method (← eat .semi ts)
  let (probe,ts) ← match pre with
    | none => direct m.key ts
    | some (s,_) => indirect s m.key ts
  let ts ← eat (.word counter) ts
  let ts ← take [.increment,.semi,.rc,.rc] (← inlineToken ts)
  let ts ← if m.form == .declaration then some ts else eat .semi ts
  let (call,ts) ← invocation m ts
  let (final,ts) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word counter,.comma] ts)
  let [] ← message ts | none
  return ⟨counter,initial,m,probe,call,final⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.source ts
  if p.scoped then some p else none

theorem parsed {ts p} (ok : parse ts = some p) :
    Read.source ts = some p ∧ p.scoped = true := by
  cases read : Read.source ts with
  | none => simp [parse,read] at ok
  | some candidate =>
    cases valid : candidate.scoped with
    | false => simp [parse,read,valid] at ok
    | true =>
      have eq : candidate = p := by simpa [parse,read,valid] using ok
      subst p
      exact ⟨rfl,valid⟩
end JsProof.Test262.Classes.Restricted
