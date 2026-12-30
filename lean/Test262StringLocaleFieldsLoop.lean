import Test262StringCaseChecks
import Test262StringLocaleLegacy

/-! Construct a String wrapper after converting an ordinary object.
Only the actual input to the locale method needs host evidence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringLocaleFields
open Objects
open StringScripts (World evaluate)
open Values (Text)
open StringLocale (initial site)
open StringCaseChecks (Loop Constructed constructed Missing missing missing_read)
open StringCalls (ops remember)

def loopRun (p : Loop) : Option World := do
  let (v,h) ← evaluate p.source initial
  let (x,u) ← StringLocaleLegacy.invoke p.call (remember p.name v h)
  if x = p.expected ∧ x.length ≤ 9007199254740991 then
    let a ← missing u x "index"
    let b ← missing a p.expected "index"
    let c ← missing b x "input"
    missing c p.expected "input"
  else none

def Looped (p : Loop) :=
  ∃ v h r t u x a b c final, evaluate p.source initial = some (v,h) ∧
    Constructed (remember p.name v h) (.name p.name) r t ∧
    StringMethodLoan.Resolved (site p.direction) t r u ∧
    ∃ z, Strings.LocaleCase.Normal Strings.LocaleCase.admitted p.direction ops u r x z ∧
      (∀ engine, Strings.LocaleCase.Observed engine →
        Strings.LocaleCase.execute engine p.direction ops u r = some (.ok x,z)) ∧
      StringUnitLoop.Measured x p.expected ∧
      Missing z x "index" a ∧ Missing a p.expected "index" b ∧
      Missing b x "input" c ∧ Missing c p.expected "input" final ∧
      StringUnitLoop.Iterations x p.expected 0

theorem looped {p : Loop} (ok : loopRun p = some final) : Looped p := by
  obtain ⟨⟨v,h⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,z⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨r,t,u,base,look,normal,active⟩ := StringLocaleLegacy.invoked call
  dsimp only at rest
  split at rest
  next cond =>
    obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨b,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨c,third,last⟩ := Assign.bind_some_iff.mp rest
    have small : x.length ≤ 2^53 := Nat.le_trans cond.2 (by decide)
    have ready := (StringUnitLoop.loop_iff small (x:=x) (y:=p.expected)
      (by rw [← cond.1];exact small)).mpr cond.1
    exact ⟨v,h,r,t,u,x,a,b,c,final,init,constructed base,look,z,normal,active,ready.1,
      missing_read first,missing_read second,missing_read third,missing_read last,ready.2⟩
  next => cases rest

end JsProof.Test262.StringLocaleFields
