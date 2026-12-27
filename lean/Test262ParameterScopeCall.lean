import Test262ParameterScopeClosure
import Test262ParameterScopeDispatch

/-!
FunctionDeclarationInstantiation creates the formal environment before
its initializers, then a separate variable environment for this body.
The suspended generator receives both environments before its first next.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

def Program.base (p : Program) : Store :=
  let probes := p.probes.map (fun name => (name,some (Cell.value .undef)))
  {global := (p.outer,some (.value (p.before.getD .undef))) :: probes,
   parameter := [(p.formal,none)]}

def Initial.eval (s : Store) (v : Datum) (init : Initial) : Option (Cell × Store) := do
  if v = .undef then
    match init with
    | .literal x => return (.value x,s)
    | .probe c => return (c.cell parameters,← c.save s parameters)
  return (.value v,s)

inductive Evaluated (s : Store) : Datum → Initial → Cell → Store → Prop where
  | supplied : v ≠ .undef → Evaluated s v init (.value v) s
  | literal : Evaluated s .undef (.literal v) (.value v) s
  | probe {c : Capture} : c.save s parameters = some next →
      Evaluated s .undef (.probe c) (c.cell parameters) next

theorem evaluated {init : Initial} {s v value next}
    (ok : init.eval s v = some (value,next)) : Evaluated s v init value next := by
  unfold Initial.eval at ok
  split at ok
  · rename_i empty
    cases empty
    cases init with
    | literal => cases ok; exact .literal
    | probe c =>
      obtain ⟨_,saved,ok⟩ := Defaults.splitBind ok
      cases ok
      exact .probe saved
  · rename_i defined
    cases ok
    exact .supplied defined

def Program.enter (p : Program) (s : Store) (bound : Cell) : Store :=
  let initialized := s.put .parameter p.formal (some bound)
  let initial := if p.localName = p.formal then bound else .value .undef
  initialized.put .variable p.localName (some initial)

def Program.prepare (p : Program) : Option Store := do
  let ticket ← p.target.ticket p.supplied
  let v ← ticket.input
  let (bound,after) ← p.initial.eval p.base v
  return p.enter after bound

def Prepared (p : Program) (s : Store) : Prop :=
  ∃ ticket bound after, Dispatch p.target p.supplied ticket ∧
    ticket.input = some (p.supplied.getD .undef) ∧
    Evaluated p.base (p.supplied.getD .undef) p.initial bound after ∧
    s = p.enter after bound

theorem prepared {p : Program} {s} (ok : p.prepare = some s) : Prepared p s := by
  rw [Program.prepare] at ok
  obtain ⟨ticket,issued,ok⟩ := Defaults.splitBind ok
  obtain ⟨input,read,ok⟩ := Defaults.splitBind ok
  obtain ⟨⟨bound,after⟩,did,final⟩ := Defaults.splitBind ok
  have evidence := dispatched issued
  have actual := evidence.argument
  rw [actual] at read
  cases read
  cases final
  exact ⟨ticket,bound,after,evidence,actual,evaluated did,rfl⟩

inductive Status where
  | entered | suspended
  deriving Repr, DecidableEq

def Target.status (t : Target) : Status := if t.deferred then .suspended else .entered

def deliver : Status → Bool → Store → Option Store
  | .entered,false,s | .suspended,true,s => some s
  | _,_,_ => none

theorem delivered {t : Target} {resume s after}
    (go : deliver t.status resume s = some after) : t.deferred = resume ∧ after = s := by
  rw [Target.status] at go
  cases defer : t.deferred <;> cases resume <;> rw [defer] at go <;> cases go <;> exact ⟨rfl,rfl⟩

theorem waiting {t : Target} (deferred : t.deferred = true) (s : Store) :
    deliver t.status false s = none ∧ deliver t.status true s = some s := by
  rw [Target.status,deferred]
  exact ⟨rfl,rfl⟩
end JsProof.Test262.ParameterScope
