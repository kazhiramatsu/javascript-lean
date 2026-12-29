import Test262AtomicCapturedGrow

/-!
Each index object calls one mutator. The block size is observed through the same view before and after conversion. A zero-sized live block and a detached block remain distinct states.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCaptured
open Objects.TypedArrays (Element Fixed Witness Capacity)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)
open TypedArraySetup (Extent)
open AtomicCell (Step Call Log)

inductive Change where
  | detach | shrink | resize | grow
  deriving Lean.ToExpr, Repr, DecidableEq

def Change.name : Change → String
  | .detach => "ab"
  | .shrink | .resize => "rab"
  | .grow => "gsab"

def Change.growing : Change → Bool
  | .grow | .resize => true
  | _ => false

def Change.shared (m : Change) := decide (m = .grow)

def Change.layout (m : Change) : Layout :=
  ⟨.int32,0,if m = .detach then some 1 else none⟩

def Change.initial (m : Change) : Nat := if m.growing then 0 else 4

def Change.last : Change → Capacity
  | .detach => .detached
  | .shrink => .live 0
  | .resize | .grow => .live 4

def byteLength : Capacity → Nat
  | .detached => 0
  | .live n => n

def Change.before (m : Change) := m.layout.record (.live m.initial)

def Change.after (m : Change) := m.layout.record m.last

def Change.count (m : Change) : Nat := if m.growing then 0 else 1

theorem Change.witness (m : Change) :
    m.before.length = some m.count ∧ m.before.view = m.after.view ∧
    m.after.byteLength = byteLength m.last ∧
    (m.growing = true → m.after.length = some 1) ∧
    (m.growing = false → m.after.length = none ∨ m.after.length = some 0) := by
  cases m
  · exact ⟨rfl,rfl,rfl,fun h => Bool.noConfusion h,fun _ => .inl rfl⟩
  · exact ⟨rfl,rfl,rfl,fun h => Bool.noConfusion h,fun _ => .inr rfl⟩
  · exact ⟨rfl,rfl,rfl,fun _ => rfl,fun h => Bool.noConfusion h⟩
  · exact ⟨rfl,rfl,rfl,fun _ => rfl,fun h => Bool.noConfusion h⟩

def Resized (old current : Nat) :=
  let setup := Extent.mk old 4
  let target := Extent.mk current 4
  setup.resize current true = (true,target) ∧
  ∀ (h : Bytes) (i : Nat),
    (i < min old current → TypedArrayResize.reallocate setup (true,target) h bufferId i = h bufferId i) ∧
    (old ≤ i → i < current → TypedArrayResize.reallocate setup (true,target) h bufferId i = 0) ∧
    (∀ j, j ≠ bufferId → TypedArrayResize.reallocate setup (true,target) h j i = h j i)

theorem resized (bound : current ≤ 4) : Resized old current := by
  refine ⟨?_,fun h i => TypedArrayResize.retained ⟨old,4⟩ ⟨current,4⟩ h i⟩
  rw [Extent.resize,decide_eq_true bound]; rfl

/-- The host transfer, the private reallocation and the shared length
publication have distinct effects even if byteLength agrees afterwards. -/
def Change.Realized : Change → Prop
  | .detach => TypedArraySetup.Detached Change.detach.layout 4
  | .shrink => Resized 4 0
  | .resize => Resized 0 4
  | .grow => ∀ little, ∃ id, Published id little zeros ∧
      (counter id little).read (publish id little zeros) = byteLength Change.grow.last ∧
      ∀ order, (Span.mk bufferId 0 4 order).read (publish id little zeros) = 0

theorem Change.realized (m : Change) : m.Realized := by
  cases m
  · exact TypedArraySetup.detach _ _
  · exact resized (by decide)
  · exact resized (by decide)
  · intro little
    obtain ⟨id,grown⟩ := allocation little
    exact ⟨id,grown,grown.length,grown.fresh_zero⟩

structure State where
  capacity : Capacity
  hooks : Nat

def Change.begin (m : Change) (previous : Nat) : State := ⟨.live m.initial,previous⟩

def Change.endState (m : Change) (previous : Nat) : State := ⟨m.last,previous+1⟩

def Change.convert (m : Change) (s : State) : Except Fault Nat × State :=
  (.ok 0,⟨m.last,s.hooks+1⟩)

theorem Change.effect (m : Change) (previous : Nat) :
    m.Realized ∧ m.convert (m.begin previous) = (.ok 0,m.endState previous) :=
  ⟨m.realized,rfl⟩

end JsProof.Test262.AtomicCaptured
