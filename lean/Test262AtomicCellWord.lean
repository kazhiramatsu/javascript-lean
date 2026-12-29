import Test262AtomicCellScalar

/-!
Closed, finite integer operands. Numeric results of addition and subtraction must fit the exact range of Number unless the lane is BigInt. Both compareExchange arguments are converted before the equality test. A failed CAS is a read. The store return value precedes narrowing to the selected lane.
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
open AtomicAccess (Op)
open TypedArrayResize (format)

inductive Motion where
  | read | write | modify
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Step where
  | read (atomic : Bool)
  | write (atomic : Bool) (x : Scalar)
  | exchange (x : Scalar)
  | compare (expected replacement : Scalar)
  | arithmetic (subtract : Bool) (x : Scalar)
  | bit (op : Bit) (x : Scalar)
  deriving Lean.ToExpr, Repr, DecidableEq

def Step.atomic : Step → Bool
  | .read a | .write a _ => a
  | _ => true

def Step.operation : Step → AtomicAccess.Op
  | .read _ => .load
  | .write _ _ => .store
  | .exchange _ => .exchange
  | .compare _ _ => .compareExchange
  | .arithmetic false _ => .add
  | .arithmetic true _ => .sub
  | .bit .band _ => .band
  | .bit .bor _ => .bor
  | .bit .bxor _ => .bxor

structure Reply where
  move : Motion
  result : Int
  word : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def delta (subtract : Bool) (x y : Int) := if subtract then x - y else x + y

def transfer (f : Format) (before : Nat) : Step → Option Reply
  | .read _ => some ⟨.read,f.interpret before,before⟩
  | .write _ x => do
    let z ← integer f x
    pure ⟨.write,z,residue f.width z⟩
  | .exchange x => do
    let z ← integer f x
    pure ⟨.modify,f.interpret before,residue f.width z⟩
  | .compare expected replacement => do
    let old ← integer f expected
    let new ← integer f replacement
    if before = residue f.width old then
      pure ⟨.modify,f.interpret before,residue f.width new⟩
    else
      pure ⟨.read,f.interpret before,before⟩
  | .arithmetic subtract x => do
    let z ← integer f x
    let d := delta subtract (f.interpret before) (f.interpret (residue f.width z))
    guard (fits f d)
    pure ⟨.modify,f.interpret before,residue f.width d⟩
  | .bit op x => do
    let z ← integer f x
    pure ⟨.modify,f.interpret before,op.zip f.width before (residue f.width z)⟩

inductive Transfer (f : Format) (before : Nat) : Step → Reply → Prop where
  | read : Transfer f before (.read a) ⟨.read,f.interpret before,before⟩
  | write : integer f x = some z →
      Transfer f before (.write a x) ⟨.write,z,residue f.width z⟩
  | exchange : integer f x = some z →
      Transfer f before (.exchange x) ⟨.modify,f.interpret before,residue f.width z⟩
  | replace : integer f expected = some old → integer f replacement = some new →
      before = residue f.width old →
      Transfer f before (.compare expected replacement) ⟨.modify,f.interpret before,residue f.width new⟩
  | mismatch : integer f expected = some old → integer f replacement = some new →
      before ≠ residue f.width old →
      Transfer f before (.compare expected replacement) ⟨.read,f.interpret before,before⟩
  | arithmetic : integer f x = some z →
      d = delta subtract (f.interpret before) (f.interpret (residue f.width z)) →
      fits f d = true →
      Transfer f before (.arithmetic subtract x) ⟨.modify,f.interpret before,residue f.width d⟩
  | bit : integer f x = some z →
      Transfer f before (.bit op x)
        ⟨.modify,f.interpret before,op.zip f.width before (residue f.width z)⟩

theorem transfer_iff : transfer f before step = some out ↔ Transfer f before step out := by
  constructor
  · intro ok
    cases step with
    | read => cases ok; exact .read
    | write =>
      obtain ⟨z,arg,eq⟩ := unpack ok
      cases eq
      exact .write arg
    | exchange =>
      obtain ⟨z,arg,eq⟩ := unpack ok
      cases eq
      exact .exchange arg
    | compare =>
      obtain ⟨old,a,tail⟩ := unpack ok
      obtain ⟨new,b,eq⟩ := unpack tail
      split at eq
      next same => cases eq; exact .replace a b same
      next diff => cases eq; exact .mismatch a b diff
    | arithmetic =>
      obtain ⟨z,arg,rest⟩ := unpack ok
      obtain ⟨_,small,eq⟩ := unpack rest
      cases eq
      exact .arithmetic arg rfl (GeneratorMeta.guarded small)
    | bit =>
      obtain ⟨z,arg,eq⟩ := unpack ok
      cases eq
      exact .bit arg
  · intro step
    cases step with
    | read => rfl
    | write arg | exchange arg | bit arg => exact repack arg rfl
    | replace a b same => exact repack a (repack b (ite_eq_left same))
    | mismatch a b diff => exact repack a (repack b (ite_eq_right diff))
    | arithmetic arg eq small =>
      subst_vars
      refine repack arg (repack (x:=()) ?_ rfl)
      rw [small];rfl

theorem Transfer.bounded (ok : Transfer f before step out) (b : before < 256^f.width) :
    out.word < 256^f.width := by
  cases ok with
  | read | mismatch => exact b
  | bit => exact Bit.bounded ..
  | _ => exact residue_bound ..

theorem Transfer.previous (ok : Transfer f before step out) (kind : f.floating = false)
    (read : out.move ≠ .write) : f.box out.result = f.decode before := by
  rw [decoded kind]
  cases ok <;> first | rfl | exact (read rfl).elim

theorem Transfer.same_word (ok : Transfer f before step out) (read : out.move = .read) :
    out.word = before := by cases ok <;> first | rfl | cases read

theorem Transfer.store (ok : Transfer f before (.write a x) out) :
    ∃ z, integer f x = some z ∧ out = ⟨.write,z,residue f.width z⟩ := by
  cases ok with | write arg => exact ⟨_,arg,rfl⟩

theorem Transfer.cas (ok : Transfer f before (.compare x y) out) (little : Bool)
    (valid : before < 256^f.width) :
    ∃ old new, integer f x = some old ∧ integer f y = some new ∧
      (out.move = .modify ↔ ∀ i, i < f.width →
        octet little f.width before i = octet little f.width (residue f.width old) i) ∧
      (out.move = .modify → out.word = residue f.width new) ∧
      (out.move ≠ .modify → out.move = .read ∧ out.word = before) := by
  cases ok with
  | replace a b same =>
    refine ⟨_,_,a,b,⟨fun _ => (byteEquality little valid (residue_bound ..)).mp same,
      fun _ => rfl⟩,fun _ => rfl,fun no => (no rfl).elim⟩
  | mismatch a b diff =>
    refine ⟨_,_,a,b,⟨?_,?_⟩,?_,fun _ => ⟨rfl,rfl⟩⟩
    · intro no; cases no
    · intro equal
      exact (diff ((byteEquality little valid (residue_bound ..)).mpr equal)).elim
    · intro no; cases no

end JsProof.Test262.AtomicCell
