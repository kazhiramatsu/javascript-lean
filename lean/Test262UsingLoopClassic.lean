import Test262UsingLoopInput
import NumberOrder

/-!
ForStatement with one proven iteration. Compare the actual Number in the loop cell twice. Increment performs ordinary Get and Set. The loop lexical environment is disposed only after the second comparison fails.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingLoop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)

def test (f : Frame) : Option Bool := do
  let .primitive (.number n) ← ResourceEffect.lookup f.env f.heap "i" | none
  return n.lt (.ofNat 1)

def Tested (f : Frame) (result : Bool) : Prop :=
  ∃ n, ResourceStack.Reads f.env.family f.heap f.env.scope "i" (.primitive (.number n)) ∧
    n.lt (.ofNat 1) = result

theorem tested {f result} (ok : test f = some result) : Tested f result := by
  obtain ⟨v,got,rest⟩ := unpack ok
  cases v with
  | primitive x =>
    cases x <;> cases rest
    exact ⟨_,(ResourceEffect.looked_up got).2,rfl⟩
  | _ => cases rest

def classic (p : Program) (f : Frame) : Option Frame := do
  let i ← ResourceEffect.ref f.env f.heap "resource"
  let (item,t) ← install p f i
  guard (test t = some true)
  let u ← snapshot inside t
  let h ← ResourceEffect.increment u.env u.heap u.env.scope "i"
  let v := {u with heap:=h}
  guard (test v = some false)
  release item inside v

def Counted (u : Frame) (h : World) : Prop :=
  let ops := ResourceStack.calls u.env.family
  ∃ n x, Get ops u.heap u.env.scope (key "i") (.object u.env.scope)
      u.heap.nodes.length (.normal (.primitive (.number n)),u.heap) ∧
    Arrays.asLength n = some x ∧ x < Arrays.maxLength ∧
    Objects.Set ops u.heap u.env.scope (key "i") (num (x+1))
      (.object u.env.scope) 1 (.normal true,h)

def Classic (p : Program) (f out : Frame) : Prop :=
  ∃ i item t u h, ResourceEffect.ref f.env f.heap "resource" = some i ∧
    Installed p f i item t ∧ Tested t true ∧ Recorded inside t u ∧ Counted u h ∧
    Tested {u with heap:=h} false ∧ Released item inside {u with heap:=h} out

theorem counted {p f out} (ok : classic p f = some out) : Classic p f out := by
  obtain ⟨i,ref,rest⟩ := unpack ok
  obtain ⟨⟨item,t⟩,got,rest⟩ := unpack rest
  obtain ⟨_,yes,rest⟩ := unpack rest
  obtain ⟨u,seen,rest⟩ := unpack rest
  obtain ⟨h,inc,rest⟩ := unpack rest
  obtain ⟨_,no,done⟩ := unpack rest
  exact ⟨i,item,t,u,h,ref,installed got,tested (gate.mp yes),recorded seen,
    ResourceEffect.counted inc,tested (gate.mp no),released done⟩

end JsProof.Test262.UsingLoop
