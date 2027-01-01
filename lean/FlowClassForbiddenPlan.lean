import FlowMachine
import ValueModel
import Test262ClassForbiddenMethod

/-!
The extension in this profile is a projection of an optional own caller
property on the helper function. Allowed hosts have stable, pure reads.
The accessor case is a separate VM request. An absent property selects
the sentinel without looking up Function.prototype.caller.

The ES5 function Get rules (JsPrettyRules.v, red_spec_object_get_1_function)
filter a value after Get. This model uses the later restricted-method
profile's own-name and admissible-observation rules instead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.RestrictedFlow
open Restricted
open Flow (Runs)

structure World where
  host : Own
  count : Nat

inductive Request where
  | getter (observed : Answer)
  | helper
  | call (method : Method) (body : Probe)
  | resume (method : Method) (body : Probe)

inductive Result where
  | property (value : Answer)
  | returned
  | suspended (method : Method) (body : Probe)
  | completed (value : Values.Datum)

abbrev Task := Flow.Plan World Request Result

def require (p : Prop) [Decidable p] : Task Unit :=
  if p then .done () else .blocked "restricted method check"

def readHelper : Task Result := .read fun s =>
  match s.host with
  | .absent => .done (.property .sentinel)
  | .present .data _ answer => .done (.property answer)
  | .present .accessor _ answer => .send (.getter answer)

def change (edit : Change) : Task Unit :=
  .read fun s => .write {s with host := s.host.update edit} (.done ())

def query (b : Indirect) : Task Restricted.Execution :=
  .read fun before =>
  let define := before.host.configurable && b.enabled
  let update : Task Unit := if define then change b.change else .done ()
  update.bind fun _ => .request .helper fun
    | .property v => .read fun after =>
      .done ⟨before.host,define,after.host,v,before.host.configurable && b.verify,
        decide (v ≠ .sentinel)⟩
    | _ => .blocked "expected a caller observation"

def compare (expected : Nat) (r : Restricted.Execution) : Task Unit :=
  let numeric := if r.compare then require (r.value = .number expected) else .done ()
  numeric.bind fun _ =>
  if r.distinguish then require (r.value ≠ .active) else .done ()

def test (m : Method) : Probe → Task Unit
  | .direct key expected =>
    .read fun _ => require (m.names.contains key.text = expected)
  | .indirect b => (query b).bind (compare b.expected)

def increment : Task Unit := .read fun s =>
  (require (s.count < 9007199254740991)).bind fun _ =>
    .write {s with count := s.count + 1} (.done ())

def runBody (m : Method) (b : Probe) : Task Unit := (test m b).bind fun _ => increment

def expand : Flow.Expansion World Request Result
  | .getter a => .done (.property a)
  | .helper => readHelper
  | .call m b =>
    if m.generator then .done (.suspended m b)
    else (runBody m b).bind fun _ => .done .returned
  | .resume m b =>
    if m.generator then (runBody m b).bind fun _ => .done (.completed .undef)
    else .blocked "receiver is not a suspended generator"

abbrev machine := Flow.plain expand

variable {A : Type} {s t : World} {out : A} {p : Prop} [Decidable p]

theorem requires : Runs machine (require p) s () t ↔ p ∧ s = t := by
  rw [require]
  split
  · rename_i yes
    rw [Runs.done_iff,and_iff_right rfl,and_iff_right yes]
  · rename_i no
    exact ⟨fun bad => (by cases bad),fun fail => False.elim (no fail.1)⟩

theorem require_bind {k : Unit → Task A} :
    Runs machine ((require p).bind k) s out t ↔ p ∧ Runs machine (k ()) s out t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,test,rest⟩
    obtain ⟨yes,rfl⟩ := requires.mp test
    exact ⟨yes,rest⟩
  · rintro ⟨yes,rest⟩; exact ⟨(),_,requires.mpr ⟨yes,rfl⟩,rest⟩

theorem request {q : Request} {k : Result → Task A} :
    Runs machine (.request q k) s out t ↔
      ∃ r mid, Runs machine (expand q) s r mid ∧ Runs machine (k r) mid out t :=
  Runs.request_iff.trans (and_iff_right trivial)

theorem after_check {x : Task Unit} {done : A} :
    Runs machine (x.bind (fun _ => .done done)) s out t ↔
      Runs machine x s () t ∧ done = out := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩; cases last; exact ⟨first,rfl⟩
  · rintro ⟨run,rfl⟩; exact ⟨(),_,run,.done⟩

end JsProof.Test262.Classes.RestrictedFlow
