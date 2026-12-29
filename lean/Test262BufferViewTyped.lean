import Test262BufferViewData
import Test262TypedArraySetup

/-!
Share the original typed-array family order, projected layout and zero-length factory
operations. Prove the complete callback trace equivalent to one uniform Boolean answer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferView
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Viewed


open JsProof.Objects.TypedArrays
open TypedArrayFamily TypedArraySetup TypedArrayStates TypedArrayInstances

/-- The pinned ES2025 environment exposes Float16Array and resizable buffers,
but not the later immutable-buffer proposal. -/
def flags : Features := ⟨true,true,false⟩
def constructors := Family.all.elements true
def input := Request.via 0

inductive Mode where
  | constructorValue | direct | derived | buffer
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.sources : Mode → List Factory
  | .constructorValue => flags.direct
  | _ => factories .mutable flags

theorem Mode.selected {m f} (mem : f ∈ Mode.sources m) :
    f ∈ factories input.selection flags := by
  cases m with
  | constructorValue =>
    rw [Mode.sources,Features.only_passthrough,List.mem_singleton] at mem
    subst f
    exact .head _
  | _ => exact mem

def Mode.answer : Mode → Bool
  | .direct | .derived => true
  | .constructorValue | .buffer => false

def underlying (e : Element) (f : Factory) := input.layout e f

def typedSlots (l : Layout) (cap : Capacity) : Viewed.Slots :=
  {typed := (l.store cap).slots}

def backingRead (l : Layout) (cap : Capacity) :=
  TypedArrayBrands.enter (l.store cap) target [] Getter.buffer.entry.route

theorem read_backing (l : Layout) (n : Nat) :
    backingRead l (.live n) = some (.returned (.object bufferId)) :=
  (detach l n).readBuffer

def typed (alias : Bool) (m : Mode) (e : Element) (f : Factory) : Option Bool :=
  let recv := receiver alias
  let l := underlying e f
  let check := isView (typedSlots l (.live 0)) recv
  match m with
  | .constructorValue =>
    some (isView {typed := TypedArrayInstances.initial.slots} recv [.object (address .constructor e)])
  | .buffer =>
    match backingRead l (.live 0) with
    | some (.returned v) => some (check [v])
    | _ => none
  | .direct | .derived => some (check [target])

theorem typed_result (alias : Bool) (m : Mode) (e : Element) (f : Factory) :
    typed alias m e f = some m.answer := by
  cases m with
  | constructorValue => cases e <;> rfl
  | _ => rfl

theorem even_detached (l : Layout) (recv : Objects.Value) :
    validate (l.store .detached).slots (l.store .detached).load target = .typeError ∧
    isView (typedSlots l .detached) recv [target] = true := ⟨rfl,rfl⟩

/-- The prototype projection records default super forwarding. It does not
supply the brand. The brand comes from the underlying typed array allocation. -/
inductive Prepared (e : Element) (f : Factory) : Mode → Prop where
  | constructorValue : f = .passthrough → (TypedArrayBrands.Node.concrete e).constructible = true →
      Prepared e f .constructorValue
  | direct : Built input e f → Prepared e f .direct
  | derived : Inherits true → Built input e f → Prepared e f .derived
  | buffer : Built input e f → backingRead (underlying e f) (.live 0) =
      some (.returned (.object bufferId)) → Prepared e f .buffer

theorem prepared {m f} (e : Element) (member : f ∈ Mode.sources m) : Prepared e f m := by
  have ok := built (q := input) (kind := e) (flags := flags) rfl (Mode.selected member)
  cases m with
  | constructorValue =>
    rw [Mode.sources,Features.only_passthrough,List.mem_singleton] at member
    exact .constructorValue member (TypedArrayInstances.callable e).1
  | direct => exact .direct ok
  | derived => exact .derived (inherits true) ok
  | buffer => exact .buffer ok (read_backing ..)

structure Batch where
  alias : Bool
  mode : Mode
  expected : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Batch.probes (b : Batch) := b.mode.sources.length * constructors.length

theorem profile_size (b : Batch) : b.probes =
    if b.mode = .constructorValue then 12 else 96 := by
  obtain ⟨alias,m,e⟩ := b
  cases m <;> rfl

inductive Iterates (ok : Factory → Prop) : List Factory → Prop where
  | nil : Iterates ok []
  | next : ok f → Iterates ok tail → Iterates ok (f :: tail)

theorem iterates_iff {ok fs} : Iterates ok fs ↔ ∀ f ∈ fs, ok f := by
  constructor
  · intro visits
    induction visits with
    | nil => intro _ member;cases member
    | next first _ ih =>
      intro f member
      cases member with
      | head => exact first
      | tail _ rest => exact ih _ rest
  · intro all
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      exact .next (all _ (.head _)) (ih (fun x mem => all x (.tail _ mem)))

def Batch.Executed (b : Batch) : Prop :=
  Iterates (fun f => Visits (fun e =>
    Prepared e f b.mode ∧ typed b.alias b.mode e f = some b.expected) constructors) b.mode.sources

theorem first_factory (m : Mode) : Factory.passthrough ∈ m.sources := by
  cases m <;> exact .head _

theorem batch_iff (b : Batch) : b.mode.answer = b.expected ↔ b.Executed := by
  unfold Batch.Executed
  rw [iterates_iff]
  constructor
  · intro accepted f member
    apply visits_iff.mpr
    intro e _
    exact ⟨prepared e member,(typed_result ..).trans (congrArg some accepted)⟩
  · intro each
    have constructorsOk := each _ (first_factory b.mode)
    have executed := visits_iff.mp constructorsOk .float64 (.head _)
    exact Option.some.inj ((typed_result ..).symm.trans executed.2)

end JsProof.Test262.BufferView
