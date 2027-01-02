import FlowRefutation

/-!
A Boolean decision for each supplied contract can be separate from
its logical precondition. Prove their agreement once, then inspect
any execution, including invocations through values and constructors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

structure Gate where
  spec : Contract
  test : Heap → Val → List Val → Bool
  exact : ∀ h r args, test h r args = true ↔ spec.pre h r args

namespace Gate

def ofBool (name : String) (test : Heap → Val → List Val → Bool)
    (post : Heap → Val → List Val → Reply → Heap → Prop) : Gate :=
  ⟨⟨name,fun h r args => test h r args = true,post⟩,test,fun _ _ _ => Iff.rfl⟩

def get (gs : List Gate) : Nat → Option Gate
  | 0 => none
  | i+1 => Module.entryAt gs i

def accepts (gs : List Gate) (id : Nat) (fn : Decl) (h : Heap) (r : Val) (args : List Val) : Bool :=
  match get gs id with
  | none => false
  | some g => decide (g.spec.name = fn.name) && g.test h r args

def applies (m : Module) (gs : List Gate) (id : Nat) (s : World) (r : Val)
    (args : List Val) : Bool :=
  match Module.functionAt m id with
  | none => true
  | some fn => accepts gs id fn s.heap r args

def allow (m : Module) (gs : List Gate) : Request → World → Bool
  | .invoke id r args, s => applies m gs id s r args
  | .enterNew id fresh _ args, s => applies m gs id s (.object fresh) args
  | _, _ => true

variable {gs : List Gate} {id : Nat} {fn : Decl} {h : Heap} {r : Val} {args : List Val}

theorem get_spec : contractAt (gs.map Gate.spec) id = (get gs id).map Gate.spec := by
  cases id with
  | zero => rfl
  | succ i =>
    rw [contractAt,get]
    induction gs generalizing i with
    | nil => rfl
    | cons g gs ih => cases i with
      | zero => rfl
      | succ i => exact ih (i := i)

theorem accepts_iff : accepts gs id fn h r args = true ↔
    ∃ c, contractAt (gs.map Gate.spec) id = some c ∧ c.name = fn.name ∧ c.pre h r args := by
  rw [accepts,get_spec]
  cases get gs id with
  | none =>
    exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some g =>
    rw [Bool.and_eq_true_iff,decide_eq_true_iff,g.exact]
    exact ⟨fun ok => ⟨g.spec,rfl,ok⟩,fun ⟨_,same,ok⟩ => by cases same; exact ok⟩

theorem agrees (m : Module) (gs : List Gate) : Agrees (guarded m (gs.map Gate.spec)) (allow m gs) := by
  intro q s
  change allow m gs q s = true ↔ permit m (gs.map Gate.spec) q s
  cases q with
  | invoke id r args | enterNew id _ _ args =>
    rw [allow,applies,permit]
    cases Module.functionAt m id with
    | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
    | some fn => exact accepts_iff
  | _ => exact ⟨fun _ => trivial,fun _ => rfl⟩

theorem denied_call {m : Module} {c : Contract} {q : Request} {s u : World} {n : Nat}
    (result : inspect (Flow.expand m) (allow m gs) n (entryCall id r args) s = .failed (.denied q u)) :
    violation m (gs.map Gate.spec) id s r args c .precondition :=
  denied (q := q) (u := u) (inspected_as (agrees m gs) result)

end Gate
end JsProof.Flow.Conditions
