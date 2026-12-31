import Test262ArgumentIsolationEval

/-! A function declaration named p shadows the enclosing parameter. Calling that declaration allocates another arguments object. Its body writes the enclosing mutable function binding, not a named function-expression cell. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)

def emptyCall (m : Frame) := start ⟨true,[]⟩ [] m.heap []

def bindFunction (m : Frame) : Option Frame := do
  let (.normal (.object i),h) := DescriptorScripts.closure m.heap .opaqueFunction | none
  return {m with heap := DescriptorScripts.bindName h "p" (.object i)}

def recurse (m : Frame) (n : Nat) : Option Frame := do
  let .object i ← DescriptorScripts.lookup m.heap "p" | none
  let .opaqueFunction ← DescriptorScripts.functionAt m.heap i | none
  let inner ← emptyCall m
  let u ← ArgumentScripts.advance true false inner (parameter "p" n)
  leave true m u

def Reassigned (m : Frame) (n : Nat) (t : Frame) :=
  ∃ i child u, DescriptorScripts.lookup m.heap "p" = some (.object i) ∧
    DescriptorScripts.functionAt m.heap i = some .opaqueFunction ∧
    Entered ⟨true,[]⟩ [] m.heap [] child ∧
    ArgumentScripts.Transition true false child (parameter "p" n) u ∧
    leave true m u = some t ∧ DescriptorScripts.lookup t.heap "p" = DescriptorScripts.lookup u.heap "p"

theorem reassigned {m n t} (ok : recurse m n = some t) : Reassigned m n t := by
  unfold recurse at ok
  obtain ⟨v,h,r⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨body,f,r⟩ := unpack r
    cases body <;> try cases r
    obtain ⟨child,a,r⟩ := unpack r
    obtain ⟨u,b,d⟩ := unpack r
    exact ⟨i,child,u,h,f,entered a,ArgumentScripts.advance_iff.mp b,d,(exported d).1⟩
  | _ => cases r

def bindAndWrite (m : Frame) (invoked : Bool) (n : Nat) : Option Frame := do
  let h ← bindFunction m
  if invoked then recurse h n else ArgumentScripts.advance true false h (parameter "p" n)

theorem local_p {m invoked n t} (ok : bindAndWrite m invoked n = some t) :
    ∃ h, bindFunction m = some h ∧
      (if invoked then Reassigned h n t else ArgumentScripts.Transition true false h (parameter "p" n) t) := by
  unfold bindAndWrite at ok
  obtain ⟨h,a,b⟩ := unpack ok
  refine ⟨h,a,?_⟩
  cases invoked with
  | false => exact ArgumentScripts.advance_iff.mp b
  | true => exact reassigned b

end JsProof.Test262.ArgumentIsolation
