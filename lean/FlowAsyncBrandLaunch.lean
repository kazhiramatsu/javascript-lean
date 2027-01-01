import FlowAsyncEdgePlan
import Test262AsyncGeneratorBrandStart

/-!
Each method lookup starts from the shared prototype. Validate the
actual receiver slots even for a receiver inheriting that prototype.
An incompatible receiver produces an already rejected promise and
installs its observer before the next call enters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncBrandComposition
open AsyncGeneratorBrand
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open AsyncEdgeComposition (issue)
abbrev Client := AsyncGeneratorBrand.Program

def lookup (m : Method) : Code World (Nat × Nat) :=
  .read fun _ => fetch shared fun proto =>
    .read fun _ => fetch (member proto m.property) fun id =>
      .read fun _ => fetch (member id "call") fun call => .done (id,call)

theorem lookup_eq (m : Method) (w : World) :
    effect (lookup m) w = m.dispatch.map (fun out => (out,w)) := by
  cases m <;> rfl

def invoke (i : Nat) (c : Call) : Code World Unit :=
  (lookup c.method).bind fun (id,call) =>
    insist (decide (id = c.method.functionId)) <|
      insist (decide (call = 10)) <|
        .read fun _ => match validate none c.receiver.layout with
        | .typeError => issue (rejection i c.expected)
        | _ => .blocked "expected an incompatible receiver"

theorem invoke_eq (i c w) :
    effect (invoke i c) w = effect (issue (rejection i c.expected)) w := by
  rw [invoke,Flow.Linear.sequence,lookup_eq,dispatched]
  dsimp only [Option.map,Bind.bind,Option.bind]
  rw [show decide (c.method.functionId = c.method.functionId) = true from decide_eq_true rfl]
  change effect (.read fun _ => match validate none c.receiver.layout with
    | .typeError => issue (rejection i c.expected)
    | _ => .blocked "expected an incompatible receiver") w = _
  rw [effect,incompatible]

def invokeAllFrom : Nat → List Call → Code World Unit
  | _,[] => .done ()
  | i,c :: cs => (invoke i c).bind fun _ => invokeAllFrom (i+1) cs

theorem batch_iff {i : Nat} {cs : List Call} {s t : World} :
    Runs machine (invokeAllFrom i cs) s () t ↔
      Runs machine (issue (rejectAll i cs)) s () t := by
  induction cs generalizing i s with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    rw [invokeAllFrom,Flow.Linear.joined,rejectAll,AsyncEdgeComposition.append]
    constructor
    · rintro ⟨_,u,one,rest⟩
      rw [invoke_eq] at one
      exact ⟨u,Flow.Linear.runs_iff.mpr one,ih.mp rest⟩
    · rintro ⟨u,one,rest⟩
      exact ⟨(),u,by rw [invoke_eq]; exact Flow.Linear.runs_iff.mp one,ih.mpr rest⟩

def start (p : Client) : Code World Unit :=
  .read fun w => .write {w with data := p.initial}
    ((invokeAllFrom 0 p.calls).bind fun _ => issue p.attach)

theorem start_iff (p : Client) (w t : World) :
    effect (start p) w = some ((),t) ↔ AsyncEdge.send w.tasks p.driver.start = some t := by
  rw [← AsyncEdgeComposition.send_iff,← Flow.Linear.runs_iff,← Flow.Linear.runs_iff]
  change Runs machine (start p) w () t ↔
    Runs machine (.read fun u => .write {u with data := p.initial} (issue p.commands)) w () t
  rw [start,Runs.read_iff,Runs.write_iff,Runs.read_iff,Runs.write_iff,
    Runs.bind_iff,AsyncGeneratorBrand.Program.commands,AsyncEdgeComposition.append]
  constructor
  · rintro ⟨_,u,calls,tail⟩
    exact ⟨u,batch_iff.mp calls,tail⟩
  · rintro ⟨u,calls,tail⟩
    exact ⟨(),u,batch_iff.mpr calls,tail⟩

end JsProof.Test262.AsyncBrandComposition
