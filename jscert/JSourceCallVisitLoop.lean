import JSourceCallVisitStep

/-!
The accepted reset command first requests a loop test in the current
frame. A truthy argument also reaches the second test after the update
stores false. Neither path invokes another function.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallVisit
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

open Flow (Visits Request)

def branch (m : Flow.Module) (jump yes : Bool) : Flow.Action Flow.Val :=
  if !yes then Flow.Act.pure .undef
  else (Flow.exec m (ParsedFor.body jump)).bind fun
    | .ok _ | .error .nextLoop =>
      Flow.loopTail m (.ident "x") (ParsedFor.body jump) (some (Param.assign false))
    | .error .breakLoop => Flow.Act.pure .undef
    | .error e => Flow.Act.stop e

theorem tested (m : Flow.Module) (s : Flow.World) (x : Flow.Val) (jump : Bool)
    (op : Request) (t : Flow.World) :
    Visits (Flow.expand m) (Flow.expand m (Param.request jump false)) (Param.state s x) op t ↔
      Visits (Flow.expand m) (branch m jump (Flow.truth x)) (Param.state s x) op t := by
  constructor
  · intro seen
    cases seen with
    | read child => exact child
  · exact fun h => .read h

theorem stopped (off : Flow.truth x = false) :
    ¬ Visits (Flow.expand m) (Flow.expand m (Param.request jump false)) (Param.state s x) op t := by
  rw [tested,off]
  exact no_done

theorem second (on : Flow.truth x = true) :
    Visits (Flow.expand m) (Flow.expand m (Param.request jump false)) (Param.state s x) op t ↔
      op = Param.request jump false ∧ t = Param.state s (Flow.flag false) := by
  have repeatTest :
      Visits (Flow.expand m) (.send (Param.request jump false)) (Param.state s (Flow.flag false)) op t ↔
        op = Param.request jump false ∧ t = Param.state s (Flow.flag false) := by
    rw [at_send,or_iff_left (stopped (x := Flow.flag false) rfl)]
  rw [tested,on,← repeatTest]
  cases jump <;> constructor
  all_goals
    first
    | exact fun h => .read (.write (.read (.write (.read (.write h)))))
    | intro h
      -- Enter scope, leave scope, write the update.
      iterate 6 (cases h; rename_i h)
      exact h

theorem discarded {A : Type} {body : Flow.Action A} :
    Visits (Flow.expand m) (Flow.Act.discard body) s op t ↔ Visits (Flow.expand m) body s op t := by
  rw [Flow.Act.discard,Flow.Act.bind,Flow.Visits.bind_iff]
  exact or_iff_left (fun ⟨out,_,_,h⟩ => by cases out <;> cases h)

theorem reset :
    Visits (Flow.expand m) (Flow.exec m (Param.flow (.reset jump))) (Param.state s x) op t ↔
      op = Param.request jump false ∧
        (t = Param.state s x ∨ Flow.truth x = true ∧ t = Param.state s (Flow.flag false)) := by
  change Visits (Flow.expand m) (Flow.Act.discard (.send (Param.request jump false))) _ _ _ ↔ _
  rw [discarded,at_send]
  cases h : Flow.truth x with
  | false => rw [or_iff_left (stopped h)]; simp
  | true => rw [second h]; simp [and_or_left]

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.tested
#print axioms JsProof.JSCert.Source.CallVisit.stopped
#print axioms JsProof.JSCert.Source.CallVisit.second
#print axioms JsProof.JSCert.Source.CallVisit.discarded
#print axioms JsProof.JSCert.Source.CallVisit.reset
