import JSourceCallVisitList

/-!
A permission check returns the first failing probe in the finite list.
A successful scan is equivalent to the existence of a derivation under
the caller's permission relation. A failed scan exposes a reachable
request and excludes every possible result in that system.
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

abbrev Rule := Flow.Request → Flow.World → Bool

def permission (accepts : Rule) : Flow.Permission := fun op s => accepts op s = true

def scan (accepts : Rule) (n : Nat) (q : Code) (x : Flow.Val) (s : Flow.World) : Option Probe :=
  (candidates q n x s).find? (fun a => !accepts a.request a.state)

variable {accepts : Rule} {a : Probe} {reply : Flow.Reply}

theorem clear :
    scan accepts n q x s = none ↔
      ∀ op t, Flow.Visits (Flow.expand (moduleFor q)) (program q x) s op t → accepts op t = true := by
  rw [scan,List.find?_eq_none]
  constructor
  · intro ok op u seen
    obtain ⟨a,mem,rfl,rfl⟩ := (candidates_iff n).mp seen
    simpa using ok a mem
  · intro all a mem
    have yes := all a.request a.state ((candidates_iff n).mpr ⟨a,mem,rfl,rfl⟩)
    simp [yes]

theorem scan_iff (n : Nat) :
    Flow.Runs (Flow.system (moduleFor q) (permission accepts)) (program q x) s reply t ↔
      scan accepts n q x s = none ∧ reply = .ok (value x q) ∧ t = s := by
  rw [Flow.Runs.policy_iff,clear,and_comm,← runs_iff q x false]
  rfl

theorem first_iff :
    scan accepts n q x s = some a ↔ accepts a.request a.state = false ∧
      ∃ earlier later, candidates q n x s = earlier ++ a :: later ∧
        ∀ b ∈ earlier, accepts b.request b.state = true := by
  rw [scan,List.find?_eq_some_iff_append]
  simp

theorem first_failure (failed : scan accepts n q x s = some a) :
    a ∈ candidates q n x s ∧ accepts a.request a.state = false ∧
    Flow.Visits (Flow.expand (moduleFor q)) (program q x) s a.request a.state := by
  have mem : a ∈ candidates q n x s := List.mem_of_find?_eq_some failed
  exact ⟨mem,(first_iff.mp failed).1,(candidates_iff n).mpr ⟨a,mem,rfl,rfl⟩⟩

theorem no_run_iff (n : Nat) :
    (∀ reply t, ¬ Flow.Runs (Flow.system (moduleFor q) (permission accepts))
        (program q x) s reply t) ↔ ∃ a, scan accepts n q x s = some a := by
  constructor
  · intro absent
    cases h : scan accepts n q x s with
    | none => exact False.elim (absent _ _ ((scan_iff n).mpr ⟨h,rfl,rfl⟩))
    | some probe => exact ⟨_,rfl⟩
  · rintro ⟨a,bad⟩ _ _ ran
    cases ((scan_iff n).mp ran).1.symm.trans bad

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.clear
#print axioms JsProof.JSCert.Source.CallVisit.scan_iff
#print axioms JsProof.JSCert.Source.CallVisit.first_iff
#print axioms JsProof.JSCert.Source.CallVisit.first_failure
#print axioms JsProof.JSCert.Source.CallVisit.no_run_iff
