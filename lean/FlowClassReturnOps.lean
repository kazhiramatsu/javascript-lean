import FlowClassReturnValue

/-! Return and throw terminate a sequence without rolling back any of
    its receiver, binding, event or object changes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

variable {α β : Type}

theorem bound {p : Task α} {f : State → Option (α × State)}
    {k : α → Task β} {g : α × State → Option (β × State)}
    (first : Implements machine p f)
    (next : ∀ a, Implements machine (k a) (fun t => g (a,t))) :
    Implements machine (p.bind k) (fun s => (f s).bind g) := by
  intro s b t
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,u,run,rest⟩
    rw [first.mp run]
    exact (next a).mp rest
  · intro ok
    obtain ⟨⟨_,_⟩,run,rest⟩ := splitBind ok
    exact ⟨_,_,first.mpr run,(next _).mpr rest⟩

def execute (d : Definition) : Derived.Op → Status
  | .returns value => evalReturn value
  | .throwNull => (record .throwNull).bind fun _ => .done (.raised .nullThrown)
  | .invoke alias => invoke d alias
  | .increment name => (increment name).bind fun _ => .done .normal
  | .check name n => fetch (fun s => s.variable name) fun
    | .counter v => (compare (numeric v) (numeric n)).bind fun _ => .done .normal
    | _ => .blocked "counter check on a non-counter"
  | .test e a => test d e a

theorem execute_iff (d : Definition) (op : Derived.Op) :
    Implements machine (execute d op) (fun s => Derived.execute d s op) := by
  intro s out t
  dsimp only
  cases op with
  | returns => exact evalReturn_iff _
  | throwNull => rw [execute,record,update_bind]; exact Implements.done _
  | invoke => exact invoke_iff _ _
  | test => exact test_iff _ _ _
  | increment name =>
    exact bound (g := fun p => some (Derived.Exit.normal,p.2)) (increment_iff name)
      (fun _ => Implements.done _)
  | check name n =>
    rw [execute,fetch,Runs.read_iff,Derived.execute]
    cases s.variable name with
    | none => exact Implements.blocked _
    | some c =>
      cases c with
      | counter v =>
        dsimp only
        rw [Runs.bind_iff]
        constructor
        · rintro ⟨⟨⟩,_,checked,last⟩
          cases last
          rw [compare_iff.mp checked]
          rfl
        · intro ok
          obtain ⟨_,checked,last⟩ := splitBind ok
          cases last
          exact ⟨_,_,compare_iff.mpr checked,.done⟩
      | _ => exact Implements.blocked _

def resume (tail : Status) : Derived.Exit → Status
  | .normal => tail
  | other => .done other

def many (f : α → Status) : List α → Status
  | [] => .done .normal
  | x::xs => (f x).bind (resume (many f xs))

theorem continue_iff {p tail : Status} {f g : State → Option Outcome}
    (head : Implements machine p f) (more : Implements machine tail g) :
    Implements machine (p.bind (resume tail))
      (fun s => do let mid ← f s; Outcome.continue mid g) := by
  apply bound (g := fun mid => Outcome.continue mid g) head
  intro a
  cases a with
  | normal => exact more
  | _ => exact Implements.done _

theorem ops_iff (d : Definition) (xs : List Derived.Op) :
    Implements machine (many (execute d) xs) (fun s => executeAll d s xs) := by
  induction xs with
  | nil => exact Implements.done _
  | cons x xs ih => exact continue_iff (execute_iff d x) ih

end JsProof.Test262.Classes.ReturnFlow
