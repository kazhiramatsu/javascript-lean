import JModelProxyUpdateSelect

/-! Each assertion reads the actual state reached by preceding actions.
The reset clears the two reversed logs, retaining the counter and slots. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyChange
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId)
open Test262.ProxyQuery (setterId)
open Test262.ProxyUpdate (Section Model Memory Origin Observation Action View view ops Step)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {w : View} {k : Key} {v : V}
  {o : Origin} {a : Action} {want : Observation} {xs ys : List Action}
open ProxyCommit (demand demanded)

def read (k : Key) (v : V) : Command Memory :=
  expect (ProxyTransit.get inert k (.object targetId) targetId)
    (fun actual => Test262.Properties.same actual v)

theorem reads :
    Runs machine (read k v) h () t ↔
      Objects.Get inert h targetId k (.object targetId) h.nodes.length (.normal v,t) :=
  (ProxyCommit.equal (fun x => Test262.Properties.same_iff x v)).trans
    ((ProxyTransit.get_iff inert k (.object targetId) targetId).trans Objects.get_iff.symm)

def prevent : Command Memory :=
  expect (lift (fun h => Objects.Integrity.ordinary.prevent h targetId))
    (fun b => decide (b = true))

def action (s : Section) : Action → Command Memory
  | .assign o k v want => assign s o k v want
  | .target k v => read k v
  | .empty => read Objects.Assign.lengthKey (num 0)
  | .prevent => prevent
  | .context true => demand (fun h => decide (some h.extra.seen = h.extra.child.map Objects.Value.object))
  | .context false => demand (fun h => Test262.Properties.same h.extra.seen (.object s.exposed))
  | .saved v => demand (fun h => Test262.Properties.same h.extra.seen v)
  | .calls n => demand (fun h => decide (h.extra.calls = n))
  | .keys defined expected => demand (fun h =>
      decide ((if defined then h.extra.defined else h.extra.own).reverse = expected))
  | .reset => .read fun h => .write {h with extra.own := [],extra.defined := []} (.done ())

theorem step_iff : Runs machine (action s a) h () t ↔ Test262.ProxyUpdate.Step s h a t := by
  cases a with
  | assign => exact assigns
  | target | empty => exact reads
  | prevent =>
    exact ProxyCommit.bool.trans (atomic (fun h => Objects.Integrity.ordinary.prevent h targetId))
  | calls | keys => rw [action,demanded,decide_eq_true_iff,Test262.ProxyUpdate.Step]
  | saved => rw [action,demanded,Test262.Properties.same_iff,Test262.ProxyUpdate.Step]
  | context child =>
    cases child
    · rw [action,demanded,Test262.Properties.same_iff,Test262.ProxyUpdate.Step]
    · rw [action,demanded,decide_eq_true_iff,Test262.ProxyUpdate.Step]
  | reset =>
    rw [action,Runs.read_iff,Runs.write_iff,Runs.done_iff,Test262.ProxyUpdate.Step]
    exact ⟨fun a => a.2,fun a => ⟨rfl,a⟩⟩

theorem started :
    Test262.ProxyUpdate.Trace s h xs ↔ ∃ t, Walk (action s) h xs t := by
  refine ProxyCommit.program (edge := Test262.ProxyUpdate.Step s) (fun _ => .done) ?_ step_iff
  intro h a tail
  constructor
  · intro tr; cases tr with | more first last => exact ⟨_,first,last⟩
  · exact fun ⟨_,first,last⟩ => .more first last

end JsProof.JSCert.Registered.ProxyChange
