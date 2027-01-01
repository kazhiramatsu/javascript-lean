import FlowClassBindingsSelect
import FlowClassBindingsRead

/-! Calls inside queries are restricted to readers. They still go through
    the same request and closure machinery as statement calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def readMethod (f : Closure) : Task V :=
  match f.action with
  | .read _ => (invoke f).bind checked
  | .write .. => .blocked "mutating call in a binding query"

def readResult (s : State) (f : Closure) : Option V := do
  let .read x := f.action | none
  let .value v ← s.get f.scope x | none
  return v

theorem read_method (f) : Reads machine (readMethod f) (fun s => readResult s f) := by
  intro s v t
  obtain ⟨scope,probe⟩ := f
  cases probe with
  | write => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | read x =>
    dsimp only [readMethod,readResult]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,u,one,last⟩
      obtain ⟨rfl,rfl⟩ := checked_iff.mp last
      have get : Runs machine (get scope x) s (.value v) u :=
        (expand_iff _).mpr ((invoke_iff _).mp one)
      obtain ⟨ok,rfl⟩ := (get_iff _ _).mp get
      dsimp only at ok
      rw [ok]
      exact ⟨rfl,rfl⟩
    · rintro ⟨ok,rfl⟩
      obtain ⟨answer,got,last⟩ := Defaults.splitBind ok
      cases answer <;> cases last
      refine ⟨.value v,_,(invoke_iff _).mpr ((expand_iff _).mp ?_),.done⟩
      exact (get_iff scope x).mpr ⟨got,rfl⟩

def term : Term → Task V
  | .scalar v => .done (.scalar v)
  | .read x => outside x
  | .invoke target => (select target).bind readMethod

theorem term_iff (e) : Reads machine (term e) (fun s => Term.eval s e) := by
  cases e with
  | scalar => exact pure_read _
  | read => exact read_iff _
  | invoke target =>
    exact Reads.bind (select_iff target) (k := readMethod) (g := readResult) read_method

def query (q : Query) : Task V :=
  (term q.term).bind fun v =>
    if q.typeOf then .done (.scalar (.text (units v.typeName))) else .done v

theorem query_iff (q : Query) : Reads machine (query q) (fun s => q.eval s) := by
  apply Reads.bind (term_iff q.term) (g := fun _ v => do
    if q.typeOf then return V.scalar (.text (units v.typeName))
    return v)
  intro a
  cases q.typeOf <;> exact pure_read _

end JsProof.Test262.ClassBindings.BindingFlow
