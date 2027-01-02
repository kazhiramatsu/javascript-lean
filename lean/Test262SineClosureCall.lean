import Test262SineClosureFrame

/-!
The returned closure makes two calls in evaluation order and reads the captured denominator only after subtraction. Direct builtin and wrapper forms produce the same trace for a given approximation. Existence and uniqueness cover arbitrary Number inputs without a host error bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open Objects (Object ObjectId Heap Descriptor Get)
open GeneratorMeta (V key str num fn hidden ascii unpack repack)
open FunctionReturn (Frame Env enter fetch)
open FunctionNew (base ordinary ordinaryFunction deny)
open Compound.BinaryArithmetic (sum quotient)
open Values (Number Text)

structure Sample where
  shifted : Number
  left : Number
  right : Number
  gap : Number
  result : Number

def calculate (impl : Approx) (strict : Bool) (cb : ObjectId) (x : Number) :
    Option Sample := do
  let f := returned (factory strict cb delta) x
  let .object left ← f.get "f" | none
  let .primitive (.number arg) ← f.get "x" | none
  let .primitive (.number dx) ← f.get "dx" | none
  let shifted ← sum arg dx
  let a ← invoke impl strict left shifted
  let .object right ← f.get "f" | none
  let .primitive (.number y) ← f.get "x" | none
  let b ← invoke impl strict right y
  let gap ← difference a b
  let .primitive (.number divisor) ← f.get "dx" | none
  let result ← quotient gap divisor
  pure ⟨shifted,a,b,gap,result⟩

def callback (wrapped : Bool) : ObjectId := if wrapped then allocate.callback else 4

theorem apply_callback (impl : Approx) (strict wrapped : Bool) (x : Number) :
    invoke impl strict (callback wrapped) x = some (sine impl x) := by
  cases wrapped <;> rfl

def compute (impl : Approx) (x : Number) : Option Sample := do
  let y ← sum x delta
  let a := sine impl y
  let b := sine impl x
  let gap ← difference a b
  let result ← quotient gap delta
  pure ⟨y,a,b,gap,result⟩

theorem calls (impl : Approx) (strict wrapped : Bool) (x : Number) :
    calculate impl strict (callback wrapped) x = compute impl x := by
  cases wrapped <;> rfl

structure Computes (impl : Approx) (x : Number) (s : Sample) : Prop where
  shifted : sum x delta = some s.shifted
  left : s.left = sine impl s.shifted
  right : s.right = sine impl x
  subtract : difference s.left s.right = some s.gap
  divide : quotient s.gap delta = some s.result

theorem compute_iff {impl x s} : compute impl x = some s ↔ Computes impl x s := by
  constructor
  · intro ok
    obtain ⟨y,shift,ok⟩ := unpack ok
    obtain ⟨gap,minus,ok⟩ := unpack ok
    obtain ⟨out,divide,ok⟩ := unpack ok
    cases ok
    exact ⟨shift,rfl,rfl,minus,divide⟩
  · intro ok
    obtain ⟨y,a,b,gap,value⟩ := s
    obtain ⟨plus,x1,x2,minus,divide⟩ := ok
    dsimp only at x1 x2
    subst a b
    exact repack plus (repack minus (repack divide rfl))

theorem calculate_iff {impl x s} (strict wrapped : Bool) :
    calculate impl strict (callback wrapped) x = some s ↔ Computes impl x s := by
  rw [calls,compute_iff]

theorem total (impl : Approx) (x : Number) :
    ∃ s, Computes impl x s ∧ ∀ strict wrapped,
      calculate impl strict (callback wrapped) x = some s := by
  obtain ⟨y,plus⟩ := add_total x delta
  obtain ⟨gap,minus⟩ := difference_total (sine impl y) (sine impl x)
  obtain ⟨value,divide⟩ := divide_total gap
  let s : Sample := ⟨y,sine impl y,sine impl x,gap,value⟩
  have proof : Computes impl x s := ⟨plus,rfl,rfl,minus,divide⟩
  exact ⟨s,proof,fun strict wrapped => (calculate_iff strict wrapped).mpr proof⟩

theorem Computes.unique {impl x s t} (one : Computes impl x s) (two : Computes impl x t) :
    s = t :=
  Option.some.inj ((compute_iff.mpr one).symm.trans (compute_iff.mpr two))

end JsProof.Test262.SineClosure
