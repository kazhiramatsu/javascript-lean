import Test262ComputedReservedSyntax
import Test262ComputedOrderObserve

/-!
DefinePropertyOrThrow is the sole source of an abrupt class completion. Missing lookup data leaves run undefined. Source order and the heap after allocating the failed method remain visible.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedReserved
open Values (Text Datum Number)
open Objects
open Objects.Properties (Fields)
open ComputedOrder (Frame)

open Classes (Store)
open Properties (Applied define define_iff)

def Kind.fields (id : ObjectId) : Kind → Fields
  | .getter => { getter := some (some id), enumerable := some false, configurable := some true }
  | .setter => { setter := some (some id), enumerable := some false, configurable := some true }
  | _ => Fields.full (.data (.object id) true false true)

theorem Kind.valid (kind : Kind) (id : ObjectId) : (kind.fields id).valid = true := by
  cases kind <;> rfl

theorem Kind.configurable (kind : Kind) (id : ObjectId) (old : Descriptor) :
    ((kind.fields id).merge old).configurable = true := by
  cases kind <;> cases old <;> rfl

/-- A fresh class constructor owns the frozen data property prototype. -/
theorem blocked {o : Object} {k proto}
    (hit : o.own k = some (.data (.object proto) false false false)) (kind : Kind) (id : ObjectId) :
    define o k (kind.fields id) = none := by
  apply Properties.rejected_iff.mpr
  rintro ⟨after,installed⟩
  have ok := (Properties.update_iff hit).mp (define_iff.mpr installed)
  have change := Properties.frozen_data ok.2.1
  have bad := kind.configurable id (.data (.object proto) false false false)
  rw [change] at bad
  cases bad

/-- Replacing a configurable property preserves its original position. -/
theorem replaces {o : Object} {k old} (hit : o.own k = some old) (editable : old.configurable = true)
    (kind : Kind) (id : ObjectId) :
    ∃ next, define o k (kind.fields id) = some next ∧
      next.own k = some ((kind.fields id).merge old) ∧
      next.creationOrder = o.creationOrder ∧
      ∀ key, key ≠ k → next.own key = o.own key := by
  let next := Properties.install o k ((kind.fields id).merge old)
  have made : define o k (kind.fields id) = some next :=
    (Properties.update_iff hit).mpr ⟨kind.valid id,.inl editable,rfl⟩
  have installed := define_iff.mp made
  refine ⟨next,made,Properties.install_own ..,?_,installed.frame.2.2⟩
  rw [installed.ordered,hit]
  rfl

def start (name : String) : Option (Frame × Store) := do
  let (f,h) ← ComputedOrder.begin .instance
  let h ← Classes.define h f.ctor "name"
    (.data (.primitive (.text ((bytes name).map Char.toNat))) false false true)
  pure (f,h)

def Kind.allocate (f : Frame) (h : Store) : Kind → ObjectId × Store
  | .generator => Classes.allocateGenerator f.ctor ⟨[],{}⟩ h
  | .method (some n) =>
    Classes.allocateCode f.ctor (Classes.WithComputed.constantBody (.natural n)) h
  | _ => Classes.allocateCode f.ctor {} h

def Definition.target (f : Frame) (d : Definition) : ObjectId :=
  if d.isStatic then f.ctor else f.proto

inductive Completion where
  | normal (h : Store)
  | typeError (h : Store)
  deriving Repr

def run (f : Frame) (h : Store) : List Definition → Option Completion
  | [] => some (.normal h)
  | d::tail => do
    let (id,next) := d.kind.allocate f h
    let o ← next.node (d.target f)
    match define o d.name.key (d.kind.fields id) with
    | none => pure (.typeError next)
    | some updated => run f (next.setNode (d.target f) updated) tail

inductive Evaluation (f : Frame) : Store → List Definition → Completion → Prop
  | done : Evaluation f h [] (.normal h)
  | step {d : Definition} {id : ObjectId} {next : Store} :
      d.kind.allocate f h = (id,next) → next.node (d.target f) = some o →
      Applied o d.name.key (d.kind.fields id) updated →
      Evaluation f (next.setNode (d.target f) updated) tail result →
      Evaluation f h (d::tail) result
  | denied {d : Definition} {id : ObjectId} {next : Store} :
      d.kind.allocate f h = (id,next) → next.node (d.target f) = some o →
      (¬ ∃ updated, Applied o d.name.key (d.kind.fields id) updated) →
      Evaluation f h (d::tail) (.typeError next)

end JsProof.Test262.ComputedReserved
