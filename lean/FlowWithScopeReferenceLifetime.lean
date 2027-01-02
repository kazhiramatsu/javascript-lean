import FlowWithScopeRun

/-!
The left reference is fixed before evaluating the right expression.
For x = delete x in an ordinary with environment, deletion uncovers
the global x. Assignment still goes to the earlier base. A second
resolution would write the wrong cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeComposition
open WithScope
open GeneratorMeta (V str flag)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
variable {s t : World} {m n : Machine} {k : Stack} {ctx : Context}
  {i : ObjectId} {v : V} {x : String} {r : Reference} {frame : Record}

theorem saved_reference {dest : Sink} {arg : Right} {saved : Option Reference}
    (bound : s.target ctx dest = some saved) (evaluated : s.evaluate ctx arg = some (v,t)) :
    outcome (assign k ctx dest arg) s = (t.store v saved >>= fun u => deliver u k .normal) := by
  rw [assign_eq,WithScope.assign,bound]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [evaluated]
  rfl

def before : World := {
  next := 7
  global := [⟨"x",flag false,false⟩]
  heap := [(6,⟨.ordinary,[⟨"x",flag false,true⟩],0⟩)] }

def localContext : Context := ⟨[6],0⟩

def removed : World := {
  before with
  heap := [(6,⟨.ordinary,[],1⟩)]
  trace := [.remove (some 6) "x" true] }

def committed : World := {
  removed with heap := [(6,⟨.ordinary,[⟨"x",flag true,true⟩],2⟩)] }

theorem shifts_owner :
    before.resolve "x" localContext.scopes = some ⟨"x",some 6⟩ ∧
    before.evaluate localContext (.remove "x") = some (flag true,removed) ∧
    removed.resolve "x" localContext.scopes = some ⟨"x",some 0⟩ := ⟨rfl,rfl,rfl⟩

theorem restored (k : Stack) :
    interpreter.Edge
      ⟨before,k,.run localContext (.put (.store (.name "x")) (.remove "x"))⟩
      ⟨committed,k,.signal .normal⟩ := by
  refine ⟨rfl,?_⟩
  change outcome (assign k localContext (.store (.name "x")) (.remove "x")) before = _
  rw [saved_reference (saved := some ⟨"x",some 6⟩) rfl shifts_owner.2.1]
  rfl

theorem wrong_cell :
    removed.store (flag true) (some ⟨"x",some 0⟩) ≠ some committed := by
  intro eq
  have actual : removed.store (flag true) (some ⟨"x",some 0⟩) =
      some {removed with global := [⟨"x",flag true,false⟩]} := rfl
  rw [actual] at eq
  cases eq

theorem object_only :
    committed.field 6 "x" = some (flag true) ∧ committed.field 0 "x" = some (flag false) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.WithScopeComposition
