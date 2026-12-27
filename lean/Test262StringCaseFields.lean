import Test262StringUnitLoop
import Test262StringCaseLegacy

/-! A fresh String wrapper receives the primitive result of the
constructor's ToString. Later, length and in-range integer properties
of the casing result use the own UTF-16 rules. The two ordinary names
index and input are looked up through the projected prototype chain. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseChecks
open Objects
open StringScripts (World Argument getter evaluate)
open StringCalls (origin ops converted remember)
open StringCaseLegacy (initial)
open Values (Text)

def Constructed (h : World) (e : Argument) (v : Objects.Value) (t : World) :=
  ∃ arg u s z, evaluate e h = some (arg,u) ∧
    Strings.Coerced ops u arg .string ops.codec.asText (.normal s,z) ∧
    StringScripts.simple (.boxed (.datum (.text s))) z = some (v,t)

theorem constructed (ok : converted true e h = some (v,t)) : Constructed h e v t := by
  obtain ⟨⟨arg,u⟩,evaluated,rest⟩ := Assign.bind_some_iff.mp ok
  cases arg with
  | symbol => cases rest
  | primitive | object =>
    obtain ⟨⟨res,z⟩,cast,done⟩ := Assign.bind_some_iff.mp rest
    cases res with
    | normal s => exact ⟨_,u,s,z,evaluated,Strings.coerce_iff.mp cast,done⟩
    | typeError | throwValue => cases done

def missing (h : World) (s : Text) (name : String) : Option World := do
  let (.normal (.primitive .undef),t) ←
    Objects.get getter h origin (PrimitiveHome.key name) (.primitive (.text s)) 3 | none
  return t

def Missing (h : World) (s : Text) (name : String) (t : World) :=
  Get getter h origin (PrimitiveHome.key name) (.primitive (.text s)) 3 (.normal .undef,t)

theorem missing_read (hit : missing h s name = some t) : Missing h s name t := by
  obtain ⟨out,read,done⟩ := Assign.bind_some_iff.mp hit
  split at done
  next => cases done;exact get_iff.mpr read
  next => cases done

structure Loop where
  name : String
  source : Argument
  direction : Strings.Casing.Direction
  expected : Text
  deriving Lean.ToExpr

def Loop.call (p : Loop) : StringCaseLegacy.Invocation :=
  ⟨.string true (.name p.name),p.direction⟩

def Loop.run (p : Loop) : Option World := do
  let (v,h) ← evaluate p.source initial
  let (x,u) ← StringCaseLegacy.invoke p.call (remember p.name v h)
  if x = p.expected ∧ x.length ≤ 9007199254740991 then
    let a ← missing u x "index"
    let b ← missing a p.expected "index"
    let c ← missing b x "input"
    missing c p.expected "input"
  else none

def Loop.Passed (p : Loop) :=
  ∃ v h r t u x a b c final, evaluate p.source initial = some (v,h) ∧
    Constructed (remember p.name v h) (.name p.name) r t ∧
    StringMethodLoan.Resolved (StringCaseLegacy.site p.direction) t r u ∧
    ∃ z, Strings.Casing.Normal p.direction ops u r x z ∧
      StringUnitLoop.Measured x p.expected ∧
      Missing z x "index" a ∧ Missing a p.expected "index" b ∧
      Missing b x "input" c ∧ Missing c p.expected "input" final ∧
      StringUnitLoop.Iterations x p.expected 0

theorem Loop.passed {p : Loop} (ok : p.run = some final) : p.Passed := by
  obtain ⟨⟨v,h⟩,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,z⟩,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨r,t,u,base,look,normal⟩ := StringCaseLegacy.invoked call
  dsimp only at rest
  split at rest
  next cond =>
    obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨b,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨c,third,last⟩ := Assign.bind_some_iff.mp rest
    have small : x.length ≤ 2^53 := Nat.le_trans cond.2 (by decide)
    have ready := (StringUnitLoop.loop_iff small (x:=x) (y:=p.expected)
      (by rw [← cond.1];exact small)).mpr cond.1
    exact ⟨v,h,r,t,u,x,a,b,c,final,init,constructed base,look,z,normal,ready.1,
      missing_read first,missing_read second,missing_read third,missing_read last,ready.2⟩
  next => cases rest

end JsProof.Test262.StringCaseChecks
