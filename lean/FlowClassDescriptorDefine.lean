import FlowClassDescriptorRead
import ObjectDefineProperty

/-! ToPropertyDescriptor visits fields in their specified order.
    Both Object and Reflect perform descriptor conversion before
    inspecting the target. They report rejection differently. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DescriptorEffect
open Objects (Heap Key ObjectId Descriptor Found)
open Objects.Properties (Field Fields Hooks)
open OrdinaryAccess (Dispatcher Dispatches)
open ObjectEffect (Code next)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
  {hooks : Hooks S} {fire : Dispatcher S Q R}
open Objects.Properties (Method order)

def convert (hooks : Hooks S) (fire : Dispatcher S Q R) (id fuel : Nat) :
    Fields → List Field → Code S Q R Fields
  | d,[] => if d.valid then .done (.normal d) else .done .typeError
  | d,f :: fs =>
    next (gather hooks fire id fuel d f) fun added =>
      convert hooks fire id fuel added fs

theorem convert_iff (ok : Dispatches sys fire hooks.call) (id fuel d fs) :
    Implements sys (convert hooks fire id fuel d fs)
      (fun h => Objects.Properties.convert hooks id fuel h d fs) := by
  induction fs generalizing d with
  | nil =>
    intro h out t
    dsimp only [convert,Objects.Properties.convert,Objects.Properties.finish]
    cases d.valid <;> exact Implements.done _
  | cons f fs ih =>
    intro h out t
    rw [convert,ObjectEffect.chain (gather_iff ok id fuel d f) ih]
    dsimp only [Objects.Compound.chain,Objects.Properties.convert]
    cases Objects.Properties.fetch hooks id fuel h d f with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def descriptor (hooks : Hooks S) (fire : Dispatcher S Q R) (fuel : Nat) :
    Objects.Value → Code S Q R Fields
  | .object id => convert hooks fire id fuel {} order
  | _ => .done .typeError

theorem descriptor_iff (ok : Dispatches sys fire hooks.call) (fuel v) :
    Implements sys (descriptor hooks fire fuel v)
      (fun h => Objects.Properties.toDescriptor hooks h fuel v) := by
  cases v with
  | object id => exact convert_iff ok id fuel {} order
  | _ => exact Implements.done _

def apply (m : Method) (id : ObjectId) (k : Key) (d : Fields) :
    Code S Q R Objects.Value :=
  .read fun h =>
  match h.node id with
  | none => .blocked "missing definition target"
  | some o =>
    match Objects.Properties.define o k d with
    | none => .done (m.result id false)
    | some obj => .write (h.setNode id obj) (.done (m.result id true))

theorem apply_iff (m id k d) :
    Implements sys (apply m id k d) (fun h => Objects.Properties.applyOne m h id k d) := by
  intro h out t
  dsimp only [Objects.Properties.applyOne]
  rw [apply,Runs.read_iff]
  cases h.node id with
  | none => exact Implements.blocked _
  | some o =>
    dsimp only
    cases Objects.Properties.define o k d with
    | none => exact Implements.done _
    | some obj =>
      rw [Runs.write_iff]
      exact Implements.done _

def define (m : Method) (hooks : Hooks S) (fire : Dispatcher S Q R) (fuel : Nat)
    (target : Objects.Value) (k : Key) (attrs : Objects.Value) : Code S Q R Objects.Value :=
  match target with
  | .object id => next (descriptor hooks fire fuel attrs) (apply m id k)
  | _ => .done .typeError

theorem define_iff (ok : Dispatches sys fire hooks.call) (m fuel target k attrs) :
    Implements sys (define m hooks fire fuel target k attrs)
      (fun h => Objects.Properties.defineProperty m hooks h fuel target k attrs) := by
  cases target with
  | object id => exact ObjectEffect.chain (descriptor_iff ok _ _) (apply_iff m id k)
  | _ => exact Implements.done _

theorem rejected {h : Heap S} {m id k d o}
    (node : h.node id = some o) (no : Objects.Properties.define o k d = none) :
    Runs sys (apply m id k d) h (Method.result id false m) h := by
  rw [apply_iff]
  dsimp only [Objects.Properties.applyOne]
  rw [node]
  dsimp only
  rw [no]

theorem conversion_error {h t : Heap S} {id k attrs fuel m}
    (fail : Runs sys (descriptor hooks fire fuel attrs) h .typeError t) :
    Runs sys (define m hooks fire fuel (.object id) k attrs) h .typeError t :=
  Runs.bind_iff.mpr ⟨_,_,fail,.done⟩

theorem conversion_throw {h t : Heap S} {id k attrs fuel m err}
    (fail : Runs sys (descriptor hooks fire fuel attrs) h (.throwValue err) t) :
    Runs sys (define m hooks fire fuel (.object id) k attrs) h (.throwValue err) t :=
  Runs.bind_iff.mpr ⟨_,_,fail,.done⟩

end JsProof.Flow.DescriptorEffect
