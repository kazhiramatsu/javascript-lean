import FlowClassPrivateOrderInstall

/-! Private assignment uses the order of JSCert red_expr_assign,
    red_expr_assign_1_simple and red_expr_assign_4_put_value. The private
    target extends the ES5 reference. The brand check belongs to the
    write, after the RHS, not to resolution of the base. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateOrder.OrderFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key num)
open Classes (Address)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)

variable {h t : World} {a : Address} {s : Subject}
open ClassPrivateFields.FieldFlow (allocate)

def resolve : Option Address → Operation Address
  | some a => .done (.normal a)
  | none => (allocate (Classes.errorInstance 1 [])).bind fun id =>
    .done (.throwValue (.object id))

theorem resolve_iff (target) : Implements machine (resolve target)
    (fun h => some (ClassPrivateOrder.resolve target h)) := by
  cases target with
  | some => exact Implements.done _
  | none =>
    intro h out t
    rw [resolve,ClassPrivateFields.FieldFlow.allocate,allocate_step,
      Runs.done_iff,Option.some.injEq,pair_iff]
    rfl

def write (a : Address) (v : V) : Operation Unit :=
  .read fun h =>
  match Classes.findSlot h a with
  | none => .done .typeError
  | some (.field _) =>
    match v with
    | .primitive d => transform (writeSlot 4 a d) (Outcome.map fun _ => ())
    | _ => .blocked "non-primitive value for private field"
  | _ => .blocked "not a field"

theorem write_iff (a v) : Implements machine (write a v)
    (fun h => ClassPrivateOrder.write h a v) := by
  intro h out t
  dsimp only [write,ClassPrivateOrder.write]
  rw [Runs.read_iff]
  cases Classes.findSlot h a with
  | none => exact Implements.done _
  | some slot =>
    cases slot with
    | field =>
      cases v with
      | primitive d => exact transformed (write_slot (calls 4) a d) (Outcome.map fun _ => ())
      | _ => exact Implements.blocked _
    | _ => exact Implements.blocked _

def assign (ref : Option Address) (rhs : Operation V) : Operation V :=
  next (resolve ref) fun a =>
  next rhs fun v =>
  next (write a v) fun _ => .done (.normal v)

theorem assign_iff {f : Extract} {op : Operation V} (ref : Option Address)
    (right : Implements machine op f) :
    Implements machine (assign ref op) (ClassPrivateOrder.assign ref f) := by
  let tail := fun a v h => Compound.chain (ClassPrivateOrder.write h a v)
    (fun _ t => some (.normal v,t))
  intro start result final
  unfold assign
  refine chain (k := fun a => next op fun v => next (write a v) fun _ => .done (.normal v))
    (g := fun a h => Compound.chain (f h) (tail a)) (resolve_iff ref) ?_
  intro a h out t
  refine chain (k := fun v => next (write a v) fun _ => .done (.normal v)) (g := tail a) right ?_
  intro v u x z
  exact chain (k := fun _ => .done (.normal v)) (g := fun _ t => some (.normal v,t)) (write_iff a v)
    (fun _ => Implements.done _)

theorem uninitialized (rhs : Operation V) (h : World) :
    Runs machine (assign none rhs) h (.throwValue (.object h.nodes.length))
      (h.allocate (Classes.errorInstance 1 [])).2 :=
  Runs.bind_iff.mpr ⟨_,_,(resolve_iff none).mpr rfl,.done ..⟩

end JsProof.Test262.ClassPrivateOrder.OrderFlow
