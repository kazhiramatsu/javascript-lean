import FlowClassBindingsCall
import Test262ClassBindingsBoot

/-! Allocate outer cells in declaration order. Introduce the inner binding
    in an uninitialized state before the heritage can read or capture it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

variable {s t : State}

def reserve : Entries → Task Unit
  | [] => .done ()
  | x::xs =>
    (update fun s => {s with globals := s.globals ++ [x]}).bind fun _ =>
      reserve xs

theorem reserve_iff {xs} :
    Runs machine (reserve xs) s () t ↔ {s with globals := s.globals ++ xs} = t := by
  induction xs generalizing s with
  | nil => rw [reserve,Runs.done_iff,and_iff_right rfl,List.append_nil]
  | cons x xs ih =>
    rw [reserve,update_bind,ih]
    dsimp only
    rw [List.append_assoc]
    rfl

def openClass (cells : Entries) (name : Option String) : Task Unit :=
  (reserve cells).bind fun _ => update fun s => s.fresh name

theorem open_iff {cells name} :
    Runs machine (openClass cells name) {} () t ↔
      ({globals := cells} : State).fresh name = t := by
  rw [openClass,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,allocated,fresh⟩
    cases reserve_iff.mp allocated
    exact update_iff.mp fresh
  · exact fun eq => ⟨(),_,reserve_iff.mpr rfl,update_iff.mpr eq⟩

def early (p : EarlyRead) : Task Answer :=
  (openClass p.outer.globals (some p.name)).bind fun _ => get .inside p.parent

theorem early_iff {p : EarlyRead} {a} :
    Runs machine (early p) {} a t ↔
      p.result = some a ∧ p.outer.fresh (some p.name) = t := by
  have start : ({globals := p.outer.globals} : State) = p.outer := by
    rw [EarlyRead.outer]
    cases p.form <;> rfl
  rw [early,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,setup,lookup⟩
    have eq := open_iff.mp setup
    rw [start] at eq
    cases eq
    exact (get_iff _ _).mp lookup
  · rintro ⟨seen,rfl⟩
    refine ⟨(),_,open_iff.mpr ?_,(get_iff _ _).mpr ⟨seen,rfl⟩⟩
    rw [start]

theorem early_error {p : EarlyRead} :
    Evaluates (early p) {} .referenceError t ↔
      p.parent = p.name ∧ p.outer.fresh (some p.name) = t := by
  rw [Evaluates,Flow.VM.execution_iff,early_iff,ClassBindings.early_iff]

end JsProof.Test262.ClassBindings.BindingFlow
