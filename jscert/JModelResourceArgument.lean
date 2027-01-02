import Test262ResourceStack
import FlowLinearGuard

/-!
Materialize each disposable argument in a separate step. A resource
literal obtains its disposal key on the new heap before evaluating its
initializer. The second adopt argument sees the first one's allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Disposable
open Objects Test262 Test262.ResourceStack
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch require require_eq sequence lookup action)
variable {k : Family} {m t u : Machine} {i : ObjectId} {x : String} {op : Method}

abbrev Request := Option Resources.Request
abbrev Outcome := Except Resources.Problem V

def scalarValue (k : Family) (a : Scalar) : Code Machine V :=
  .action (fun s => scalar k s a) "missing scalar operand"

def operand (k : Family) : Arg → Code Machine V
  | .scalar a => scalarValue k a
  | .empty => .read fun s =>
    let (id,h) := s.heap.allocate plain
    .write {s with heap := h} (.done (.object id))
  | .resource f a => .read fun s =>
    let (id,h) := s.heap.allocate plain
    .write {s with heap := h} <|
    require (load k h 2 "Symbol" = some (.object 19)) <|
    require (load k h 19 (disposeSymbol f) = some (.symbol (marker f))) <|
    (scalarValue k a).bind fun v => .read fun r =>
      let o := plain.put (.symbol (marker f)) (.fresh v)
      .write {r with heap := r.heap.setNode id o} (.done (.object id))

def operands (k : Family) : Method → Code Machine Request
  | .move | .dispose => .done none
  | .adopt a b => (operand k a).bind fun v =>
      (operand k b).bind fun f => .done (some (.adopt v f))
  | .use a => (operand k a).bind fun v => .done (some (.use v))
  | .defer b => (operand k b).bind fun f => .done (some (.defer f))

theorem continueAt {A B : Type} {input : Option A} {f g : A → Option B}
    (same : ∀ a, f a = g a) : (input >>= f) = (input >>= g) := by
  cases input with
  | none => rfl
  | some a => exact same a

theorem scalarValue_eq (k : Family) (a : Scalar) (s : Machine) :
    effect (scalarValue k a) s = scalar k s a := action _ _ _

theorem operand_eq (k : Family) (a : Arg) (s : Machine) :
    effect (operand k a) s = argument k s a := by
  cases a with
  | scalar a => exact scalarValue_eq _ _ _
  | empty => rfl
  | resource f a =>
    rw [operand,effect,effect,require_eq]
    apply continueAt
    intro _
    rw [require_eq]
    apply continueAt
    intro _
    rw [sequence,scalarValue_eq]
    rfl

theorem operands_eq (k : Family) (op : Method) (s : Machine) :
    effect (operands k op) s = arguments k s op := by
  cases op with
  | move | dispose => rfl
  | use | defer => rw [operands,sequence,operand_eq]; rfl
  | adopt a b =>
    rw [operands,sequence,operand_eq]
    apply continueAt
    intro _
    rw [sequence,operand_eq]
    rfl

theorem adopted {a b : Arg} {v fn : V} :
    Runs machine (operands k (.adopt a b)) m (some (.adopt v fn)) u ↔
    ∃ mid, Runs machine (operand k a) m v mid ∧ Runs machine (operand k b) mid fn u := by
  rw [Flow.Linear.runs_iff,operands_eq,adopt_order]
  constructor
  · rintro ⟨_,s,_,_,left,right,eq⟩
    cases eq
    exact ⟨s,Flow.Linear.runs_iff.mpr ((operand_eq ..).trans left),
      Flow.Linear.runs_iff.mpr ((operand_eq ..).trans right)⟩
  · rintro ⟨s,left,right⟩
    exact ⟨v,s,fn,u,(operand_eq ..).symm.trans (Flow.Linear.runs_iff.mp left),
      (operand_eq ..).symm.trans (Flow.Linear.runs_iff.mp right),rfl⟩

end JsProof.JSCert.Registered.Disposable
