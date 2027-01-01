import FlowClassLayout
import Test262ClassGenerator

/-!
Generator creation allocates without executing the body. Resumption
marks the generator executing before dispatch, then suspends or closes
in the heap returned by the body, even on either abrupt completion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

def generator (i : Invocation) : ProgramStep ObjectId :=
  fetch (fun h => bound h i.source) fun source =>
  fetch (fun h => publicMethod h source i.method) fun id =>
  fetch (fun h => lookup id h.extra.generators) fun code =>
  fetch (receiver i source) fun r =>
  .action (fun h => some (Generators.allocate h ⟨code.1,r,i.arg,code.2⟩)) "allocate generator"

private def fromCode (i : Invocation) (src : ObjectId) (id : ObjectId)
    (h : Store) : Option (ObjectId × Store) := do
  let code ← lookup id h.extra.generators
  let r ← receiver i src h
  return Generators.allocate h ⟨code.1,r,i.arg,code.2⟩

private def start (i : Invocation) (h : Store) : Option (ObjectId × Store) := do
  let src ← bound h i.source
  let id ← publicMethod h src i.method
  fromCode i src id h

theorem generator_iff (i : Invocation) :
    Implements machine (generator i) (fun h => Generators.start h i) := by
  have ok : Implements machine (generator i) (start i) := by
    unfold generator start
    refine fetched (g := fun src h =>
      (publicMethod h src i.method).bind (fun id => fromCode i src id h)) ?_
    intro src
    refine fetched (g := fromCode i src) ?_
    intro id
    unfold fromCode
    refine fetched (g := fun (code : ObjectId × GeneratorBody) h => (receiver i src h).bind fun r =>
      some (Generators.allocate h ⟨code.1,r,i.arg,code.2⟩)) ?_
    intro code
    refine fetched (g := fun r h => some (Generators.allocate h ⟨code.1,r,i.arg,code.2⟩)) ?_
    exact fun _ => Implements.action _ _
  intro h out t
  rw [ok]
  obtain ⟨s,m,r,a⟩ := i
  cases r <;> rfl

def resolve : Iteration → ProgramStep ObjectId
  | .named name => fetch (fun h => lookup name h.extra.iterators) .done
  | .direct i => generator i

theorem resolve_iff (it : Iteration) :
    Implements machine (resolve it) (fun h => Generators.resolve h it) := by
  cases it with
  | named name =>
    exact fetched (f := fun h => lookup name h.extra.iterators)
      (k := fun i => .done i) (g := fun i h => some (i,h)) (fun i => Implements.done i)
  | direct i => exact generator_iff _

def advance (n : Nat) (id : ObjectId) (a : Activation) : Operation Generators.Result :=
  let parts := Generators.splitBody a
  .read fun h => .write (Generators.transition h id .executing)
    (transform (body n (Generators.frame a) parts.1) (Generators.finish id parts.2))

theorem advance_iff (n : Nat) (id : ObjectId) (a : Activation) :
    Implements machine (advance n id a)
      (fun h => Generators.execute (applyCode n) h id a) := by
  intro h out t
  dsimp only [advance]
  rw [Runs.read_iff,Runs.write_iff,
    transformed (body_iff (calls n) _ _) (Generators.finish id (Generators.splitBody a).2)]
  exact map_result _ _ _

def resumeAt (n : Nat) (id : ObjectId) : Operation Generators.Result :=
  fetch (fun h => Generators.status h id) fun
    | .executing => .done .typeError
    | .completed => .done (.normal ⟨.undef,true⟩)
    | .suspendedStart a | .suspendedYield a => advance n id a

theorem resume_at (n : Nat) (id : ObjectId) :
    Implements machine (resumeAt n id) (fun h => Generators.next (applyCode n) h id) := by
  intro h out t
  dsimp only [resumeAt,fetch,Generators.next]
  rw [Runs.read_iff]
  cases Generators.status h id with
  | none => exact Implements.blocked _
  | some status =>
    cases status with
    | executing | completed => exact Implements.done _
    | suspendedStart a | suspendedYield a => exact advance_iff n id a

def resume (n : Nat) (it : Iteration) : Operation Generators.Result :=
  (resolve it).bind (resumeAt n)

theorem resume_iff (n : Nat) (it : Iteration) :
    Implements machine (resume n it) (fun h => Generators.resume (applyCode n) h it) :=
  then_iff (resolve_iff it) (resume_at n)

end JsProof.Test262.Classes.ClassFlow
