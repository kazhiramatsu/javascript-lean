import Test262ArgumentIsolationInner

/-! The direct-call path always uses a fresh arguments binding of the current function. An eval expression statement discards its completion value before the explicit return. The return-eval form preserves it. -/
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

inductive Action where
  | ordinary (steps : List Statement) (target : Reference)
  | direct (returnValue : Bool)
  | inner (f : Nested) (called : Bool)
  deriving Lean.ToExpr

def Action.locals : Action → List Statement
  | .ordinary ss _ => ss
  | _ => []

def finish (m : Frame) (ss : List Text) (ref : Reference) : Option (List Text × V × Frame) := do
  return (ss,← deref m ref,m)

def body (strict : Bool) (m : Frame) : Action → Option (List Text × V × Frame)
  | .ordinary ss ref => do
    let t ← ArgumentScripts.execute strict false m ss
    finish t [] ref
  | .direct ret => do
    guard strict
    let (s,x,t) ← invokeEval m
    if ret then return ([s],x,t)
    finish t [s] (.name "arguments")
  | .inner f called => do
    guard strict
    if !called then finish m [] (.name "arguments")
    else
      let (ss,t) ← nested m f
      finish t ss (.name "arguments")

inductive Returned (strict : Bool) (m : Frame) : Action → List Text → V → Frame → Prop
  | ordinary {ss ref t v} : Steps strict false m ss t → ResultOf t ref v →
      Returned strict m (.ordinary ss ref) [] v t
  | returned {s v t} : strict = true → Evaluated m s v t → Returned strict m (.direct true) [s] v t
  | discarded {s v x t} : strict = true → Evaluated m s x t → ResultOf t (.name "arguments") v →
      Returned strict m (.direct false) [s] v t
  | uncalled {f v} : strict = true → ResultOf m (.name "arguments") v →
      Returned strict m (.inner f false) [] v m
  | invoked {f ss v t} : strict = true → NestedCall m f ss t → ResultOf t (.name "arguments") v →
      Returned strict m (.inner f true) ss v t

theorem finished {m log ref ss v t} (ok : finish m log ref = some (ss,v,t)) :
    t = m ∧ log = ss ∧ ResultOf m ref v := by
  unfold finish at ok
  obtain ⟨x,r,k⟩ := unpack ok
  cases k
  exact ⟨rfl,rfl,resolved r⟩

theorem returned {strict m a ss v t} (ok : body strict m a = some (ss,v,t)) :
    Returned strict m a ss v t := by
  cases a with
  | ordinary ops ref =>
    rw [body] at ok
    obtain ⟨u,steps,r⟩ := unpack ok
    obtain ⟨rfl,rfl,h⟩ := finished r
    exact .ordinary (ArgumentScripts.execute_iff.mp steps) h
  | direct ret =>
    rw [body] at ok
    obtain ⟨_,g,rest⟩ := unpack ok
    obtain ⟨⟨s,x,u⟩,e,rest⟩ := unpack rest
    cases ret with
    | true =>
      cases rest
      exact .returned (ScopeEval.allowed g) (evaluated e)
    | false =>
      obtain ⟨rfl,rfl,h⟩ := finished rest
      exact .discarded (ScopeEval.allowed g) (evaluated e) h
  | inner f called =>
    rw [body] at ok
    obtain ⟨_,g,rest⟩ := unpack ok
    cases called with
    | false =>
      obtain ⟨rfl,rfl,h⟩ := finished rest
      exact .uncalled (ScopeEval.allowed g) h
    | true =>
      change (nested m f >>= fun p => finish p.2 p.1 (.name "arguments")) = _ at rest
      obtain ⟨⟨src,u⟩,child,rest⟩ := unpack rest
      obtain ⟨rfl,rfl,h⟩ := finished rest
      exact .invoked (ScopeEval.allowed g) (nested_call child) h

end JsProof.Test262.ArgumentIsolation
