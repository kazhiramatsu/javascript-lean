import FlowShortRules
import FlowPowerValue

/-!
Both operand expressions run before either conversion hook. A compound
assignment binds its target once. A failed read, right operand, or
conversion ends the execution in that stage's own world. Only successful
calculation reaches the write, which itself may throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow
variable {sys : Machine} {m : Module} {s t u v w : World} {op : Binary}
  {lhs rhs : Expr} {x y : Val} {q : Reply} {raw ref : Reference}

def Eager (op : Binary) := ∀ a, shortCircuit op a = none

theorem Eager.exp : Eager .exp := fun _ => rfl

theorem Runs.eager_iff (strict : Eager op) :
    Runs sys (eval m (.binary op lhs rhs)) s q t ↔
      Follows sys s (eval m lhs) (fun a h =>
        Follows sys h (eval m rhs) (fun b j =>
          Runs sys (SourceConversion.binaryOp m op a b) j)) q t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply Runs.then_iff
  intro a h r last
  rw [combine,strict a]
  exact Runs.then_iff fun _ _ _ _ => Iff.rfl

theorem Runs.eager (left : Runs sys (eval m lhs) s (.ok x) u) (strict : Eager op)
    (right : Runs sys (eval m rhs) u (.ok y) v)
    (result : primitiveBinary op x y = some q) :
    Runs sys (eval m (.binary op lhs rhs)) s q v := by
  apply (Runs.eager_iff strict).mpr
  have last : Runs sys (SourceConversion.binaryOp m op x y) v q v := by
    rw [SourceConversion.binaryOp,result]
    exact .done
  exact .inr ⟨_,_,left,.inr ⟨_,_,right,last⟩⟩

def Changed (sys : Machine) (m : Module) (op : Binary) (rhs : Expr) (ref : Reference)
    (s : World) (q : Reply) (t : World) : Prop :=
  Follows sys s (Act.read m ref) (fun a h =>
    Follows sys h (eval m rhs) (fun b j =>
      Follows sys j (SourceConversion.binaryOp m op a b) (fun value k =>
        Runs sys (Act.write m ref value) k))) q t

theorem Runs.change_iff (strict : Eager op) :
    Runs sys (compound m (.ref raw) op (eval m rhs)) s q t ↔
      Follows sys s (pin m raw) (Changed sys m op rhs) q t := by
  rw [compound]
  apply Runs.then_iff
  intro r h out last
  unfold Changed
  apply Runs.then_iff
  intro value j result z
  rw [replaceValue,strict value]
  exact Runs.then_iff fun _ _ _ _ => Runs.then_iff fun _ _ _ _ => Iff.rfl

theorem Runs.eager_modify_iff (strict : Eager op) :
    Runs sys (eval m (.modify op lhs rhs)) s q t ↔
      Follows sys s (evaluate m lhs) (fun target h out last =>
        ∃ r, target = .ref r ∧ Follows sys h (pin m r) (Changed sys m op rhs) out last) q t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  apply Runs.then_iff
  intro target h out last
  cases target with
  | value =>
    rw [compound]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨_,eq,_⟩
      cases eq
  | ref r =>
    change Runs sys (compound m (.ref r) op (eval m rhs)) h out last ↔ _
    rw [Runs.change_iff strict]
    exact ⟨fun run => ⟨_,rfl,run⟩,fun ⟨_,same,ran⟩ => by cases same; exact ran⟩

theorem Runs.modify_abrupt {z : World} {err : Abrupt}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) u)
    (fixed : Runs sys (pin m raw) u (.ok ref) v)
    (read : Runs sys (Act.read m ref) v (.ok x) w) (strict : Eager op)
    (right : Runs sys (eval m rhs) w (.ok y) z)
    (calculate : Runs sys (SourceConversion.binaryOp m op x y) z (.error err) t) :
    Runs sys (eval m (.modify op lhs rhs)) s (.error err) t :=
  (Runs.eager_modify_iff strict).mpr (.inr ⟨_,_,target,_,rfl,.inr ⟨_,_,fixed,
    .inr ⟨_,_,read,.inr ⟨_,_,right,.inl ⟨_,calculate,rfl⟩⟩⟩⟩⟩)

end JsProof.Flow
