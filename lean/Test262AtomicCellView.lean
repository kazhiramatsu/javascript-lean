import Test262AtomicCellMemory
import Test262StringInteger

/-!
The shared setup creates one fixed Int32 view. The mutable private helper visits all eight factories in the pinned harness. Both its Number and BigInt zero strings convert exactly. The grow and shrink factory plans retain the temporary allocations. No resize or user coercion occurs after construction. The chosen view is revalidated against the same extent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

open TypedArrayFamily (Factory)

inductive Source where
  | shared | numeric | bigint
  deriving Lean.ToExpr, Repr, DecidableEq

def Source.lanes : Source → List Element
  | .shared => [.int32]
  | .numeric => AtomicAccess.signedUnsigned
  | .bigint => [.bigInt64,.bigUint64]

def Source.sharedStorage : Source → Bool
  | .shared => true
  | _ => false

def Source.factories (s : Source) : List Factory :=
  if s.sharedStorage then [.passthrough]
  else TypedArraySetup.factories .mutable ⟨true,true,false⟩

theorem factories (s : Source) (member : maker ∈ s.factories) : maker ≠ .immutable := by
  rw [Source.factories] at member
  split at member
  · cases member with
    | head => intro eq;cases eq
    | tail _ mem => cases mem
  · exact (TypedArraySetup.selected_mutable member).1

theorem source_count :
    Source.shared.factories.length = 1 ∧ Source.numeric.factories.length = 8 ∧
    Source.bigint.factories.length = 8 ∧ Source.numeric.lanes.length = 6 ∧
    Source.bigint.lanes.length = 2 := ⟨rfl,rfl,rfl,rfl,rfl⟩

def layout (e : Element) (maker : Factory) : Witness :=
  ⟨1,⟨e,0,0,if TypedArraySetup.tracks maker then none else some 4⟩,.live (4*e.bytes)⟩

def block (e : Element) : Fixed := ⟨1,0,e,4⟩

def span (e : Element) (little : Bool) := (block e).span little 0

theorem width (e : Element) (little : Bool) : (span e little).width = (format e).width :=
  (TypedArrayResize.codec e).1.symm

theorem four (e : Element) (maker : Factory) : (layout e maker).length = some 4 := by
  rw [layout]
  cases tracks : TypedArraySetup.tracks maker
  · exact (block e).length
  · let v : Objects.TypedArrays.View := ⟨e,0,0,none⟩
    change (Witness.mk 1 v (.live (4*e.bytes))).length = some 4
    rw [Objects.TypedArrays.tracking_length (v:=v) rfl (Nat.zero_le _)]
    exact congrArg some (Nat.mul_div_cancel _ e.positive)

theorem initialized (e : Element) :
    NumericText.toNumber [48] = some .posZero ∧ BigIntText.parse [48] = some 0 ∧
    (format e).encode (TypedArrayResize.zeroValue e) = some (0,false) ∧
    (format e).decode 0 = TypedArrayResize.zeroValue e :=
  ⟨by kernel_rfl,by kernel_rfl,(TypedArrayResize.codec e).2.2,(TypedArrayResize.codec e).2.1⟩

theorem configured (s : Source) (mem : maker ∈ s.factories) (e : Element) :
    TypedArraySetup.perform (TypedArraySetup.plan (4*e.bytes) maker) ⟨0,0⟩ =
      some ⟨4*e.bytes,TypedArraySetup.maximum (4*e.bytes) maker⟩ ∧
    (layout e maker).length = some 4 :=
  ⟨TypedArraySetup.sized _ _ (factories s mem),four e maker⟩

def lane (e : Element) : Bool := !(format e).floating && decide (e ≠ .clamped)

theorem lane_integer (integer : lane e = true) : (format e).floating = false := by
  have h := ((Bool.and_eq_true _ _).mp integer).1
  cases c : (format e).floating <;> rw [c] at h <;> cases h

theorem not_waiting (step : Step) :
    step.operation.waitable = false ∧ step.operation.waits = false := by
  cases step with
  | arithmetic b _ => cases b <;> exact ⟨rfl,rfl⟩
  | bit bit _ => cases bit <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem accepted (step : Step) (ok : lane e = true) : step.operation.accepts e = true := by
  cases e <;> first | rfl | exact congrArg Bool.not (not_waiting step).1 | cases ok

def firstIndex : AtomicAccess.Request Unit := fun s => (AtomicAccess.numberIndex .posZero,s)

theorem accessible (step : Step) (ok : lane e = true) (maker : Factory) (shared : Bool) :
    AtomicAccess.access step.operation ⟨some (layout e maker),shared⟩ firstIndex () =
      (.ok ⟨layout e maker,0,0⟩,()) := by
  apply AtomicAccess.reached_iff.mpr
  refine ⟨⟨layout e maker,4⟩,0,AtomicAccess.checked_iff.mpr ?_,rfl,Nat.zero_lt_succ 3,?_⟩
  · refine ⟨rfl,four e maker,accepted step ok,?_⟩
    intro wait
    rw [(not_waiting step).2] at wait
    cases wait
  · unfold AtomicAccess.Checked.loc
    dsimp only [layout]
    rw [Nat.zero_mul]

theorem within (e : Element) (little : Bool) :
    (span e little).start + (span e little).width ≤ 4*e.bytes :=
  (block e).inside (i:=0) (Nat.zero_lt_succ 3) little

end JsProof.Test262.AtomicCell
