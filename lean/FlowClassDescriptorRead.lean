import FlowClassOrdinaryGet
import ObjectToDescriptor

/-! The field lookup is separate from reading its descriptor. Absent
    fields do not run a getter. A present accessor runs with the original
    source receiver and callability is checked on the resulting heap. -/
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

def fill (hooks : Hooks S) (d : Fields) (f : Field) (v : Objects.Value) : Code S Q R Fields :=
  .read fun h =>
  match f.fill (hooks.callable h) d v with
  | some added => .done (.normal added)
  | none => .done .typeError

def consume (hooks : Hooks S) (fire : Dispatcher S Q R) (id : ObjectId)
    (d : Fields) (f : Field) : Option Descriptor → Code S Q R Fields
  | none => .done (.normal d)
  | some desc =>
    next (OrdinaryAccess.read fire (.object id) (some desc)) (fill hooks d f)

def consumed (hooks : Hooks S) (id : ObjectId) (d : Fields) (f : Field) :
    Option Descriptor → ObjectEffect.Operation S Fields
  | none => fun h => some (.normal d,h)
  | some desc => fun h => some (Objects.Properties.consume hooks d f
      (Objects.readDescriptor hooks.call h (.object id) (some desc)))

theorem fill_iff (hks : Hooks S) (d f v) :
    Implements sys (fill hks d f v)
      (fun h => some (Objects.Properties.consume hks d f (.normal v,h))) := by
  intro h out t
  dsimp only [Objects.Properties.consume]
  rw [fill,Runs.read_iff]
  cases f.fill (hks.callable h) d v <;> exact Implements.done _

theorem consume_iff (ok : Dispatches sys fire hooks.call) (id d f desc) :
    Implements sys (consume hooks fire id d f desc) (consumed hooks id d f desc) := by
  cases desc with
  | none => exact Implements.done _
  | some a =>
    intro h out t
    rw [consume,ObjectEffect.chain (OrdinaryAccess.read_iff ok ..) (fill_iff hooks d f)]
    dsimp only [consumed,Objects.Compound.chain]
    cases Objects.readDescriptor hooks.call h (.object id) (some a) with
    | mk status t => cases status <;> rfl

def gather (hooks : Hooks S) (fire : Dispatcher S Q R) (id fuel : Nat)
    (d : Fields) (f : Field) : Code S Q R Fields :=
  (OrdinaryAccess.lookup id f.key fuel).bind fun hit =>
    consume hooks fire id d f (hit.map Found.descriptor)

theorem gather_iff (ok : Dispatches sys fire hooks.call) (id fuel d f) :
    Implements sys (gather hooks fire id fuel d f)
      (fun h => Objects.Properties.fetch hooks id fuel h d f) := by
  intro h out t
  rw [gather,OrdinaryAccess.after_lookup (k := consume hooks fire id d f)
    (f := consumed hooks id d f) _ _ _ (consume_iff ok id d f)]
  dsimp only [Objects.Properties.fetch]
  cases Objects.search h id f.key fuel with
  | none => rfl
  | some hit => cases hit <;> rfl

end JsProof.Flow.DescriptorEffect
