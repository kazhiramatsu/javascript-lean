import FlowClassBindingsCall
import Test262ClassBindingsBlock

/-! The block-local cell shadows the class binding. A private access must
    resolve its name, hit the class identity and find an installed slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : State}

def checked : Answer → Task V
  | .value v => .done v
  | _ => .blocked "unexpected abrupt read"

def blockRead (l : Option Local) (name : String) : Task V :=
  let outer := (get .inside name).bind checked
  match l with
  | some loc => if loc.name = name then .done (.scalar loc.value) else outer
  | none => outer

theorem checked_iff {a v} :
    Runs machine (checked a) s v t ↔ a = .value v ∧ s = t := by
  cases a with
  | value => rw [checked,Runs.done_iff,Answer.value.injEq]
  | _ => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

theorem outer_iff (name) :
    Reads machine ((get .inside name).bind checked) (fun s => outerRead s name) := by
  intro s v t
  dsimp only [outerRead]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,got,last⟩
    obtain ⟨eq,rfl⟩ := (get_iff _ _).mp got
    obtain ⟨rfl,rfl⟩ := checked_iff.mp last
    dsimp only at eq
    rw [eq]
    exact ⟨rfl,rfl⟩
  · rintro ⟨seen,rfl⟩
    obtain ⟨a,get,ok⟩ := Defaults.splitBind seen
    cases a <;> cases ok
    exact ⟨_,_,(get_iff _ _).mpr ⟨get,rfl⟩,.done⟩

theorem block_read (l name) :
    Reads machine (blockRead l name) (fun s => ClassBindings.blockRead s l name) := by
  intro s v t
  cases l with
  | none => exact outer_iff _
  | some loc =>
    dsimp only [blockRead,ClassBindings.blockRead]
    split
    · exact pure_read _
    · exact outer_iff _

def privateSlot (d : Definition) (key : String) : V → Task V
  | .constructor =>
    match Classes.PrivateScope.resolve key [d.privateEnv] with
    | some entry =>
      if entry.owner = 0 then
        (read fun s => Defaults.lookup key s.secrets).bind fun v => .done (.scalar v)
      else .blocked "wrong declaring class"
    | none => .blocked "unbound private name"
  | _ => .blocked "missing constructor brand"

theorem private_iff (d key owner) :
    Reads machine (privateSlot d key owner)
      (fun s => do return .scalar (← hidden d s owner key)) := by
  intro s v t
  cases owner with
  | constructor =>
    dsimp only [privateSlot,hidden]
    cases Classes.PrivateScope.resolve key [d.privateEnv] with
    | none => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
    | some entry =>
      dsimp only [Bind.bind,Option.bind]
      split
      · exact Reads.bind (read_iff fun s => Defaults.lookup key s.secrets)
          (k := fun v => .done (V.scalar v)) (g := fun _ v => some (V.scalar v))
          (fun _ => pure_read _)
      · exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | _ => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

def expression (d : Definition) (l : Option Local) : Expr → Task V
  | .scalar v => .done (.scalar v)
  | .read x => blockRead l x
  | .receiver => .done .constructor
  | .newTarget => .done (.scalar .undef)
  | .functionName => .done (.scalar (.text (units d.form.display)))
  | .parent k => (read fun s => inherited s k).bind fun v => .done (.scalar v)
  | .hidden owner key => (blockRead l owner).bind (privateSlot d key)

theorem expression_iff (d l e) :
    Reads machine (expression d l e) (fun s => Expr.eval d s l e) := by
  cases e with
  | read => exact block_read _ _
  | hidden owner k =>
    exact Reads.bind (block_read l owner) (k := privateSlot d k)
      (g := fun s v => do return V.scalar (← hidden d s v k)) (private_iff d k)
  | parent k =>
    intro s v t
    dsimp only [expression,Expr.eval]
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,got,last⟩
      obtain ⟨eq,rfl⟩ := (read_iff _).mp got
      cases last
      rw [eq]
      exact ⟨rfl,rfl⟩
    · rintro ⟨seen,rfl⟩
      cases hit : inherited s k with
      | none => rw [hit] at seen; cases seen
      | some x =>
        rw [hit] at seen
        cases seen
        exact ⟨_,_,(read_iff _).mpr ⟨hit,rfl⟩,.done⟩
  | _ => exact pure_read _

theorem private_access {d l owner key v}
    (ran : Evaluates (expression d l (.hidden owner key)) s v t) :
    s = t ∧ ClassBindings.blockRead s l owner = some .constructor ∧
      ∃ value entry, v = .scalar value ∧ Defaults.lookup key s.secrets = some value ∧
        Classes.PrivateScope.Resolves key [d.privateEnv] entry ∧ entry.owner = 0 := by
  obtain ⟨ok,rfl⟩ := (expression_iff _ _ _).mp (Flow.VM.execution_iff.mp ran)
  exact ⟨rfl,hidden_actual ok⟩

end JsProof.Test262.ClassBindings.BindingFlow
