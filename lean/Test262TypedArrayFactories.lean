import Test262TypedArrayLinks

/-! The mutable factories of testTypedArray.js. For a bounded natural
length each non-buffer input (length, array of "0", array-like or
iterable) produces that many numeric or BigInt zeroes. The projection
keeps source form, every temporary buffer extent, resize and zero-copy
boundary. The programs here do not inspect any element. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArraySetup
open Objects TypedArrays TypedArrayFamily

inductive Selection where
  | mutable | buffers
  deriving Repr, DecidableEq, Lean.ToExpr

def tracks : Factory → Bool
  | .resizable | .grown | .shrunk => true
  | _ => false

def selected (s : Selection) (f : Factory) : Bool :=
  decide (f ≠ .immutable) && (decide (s = .mutable ∨ f = .buffer) || tracks f)

def factories (s : Selection) (flags : Features) := flags.factories.filter (selected s)

theorem selected_mutable {s : Selection} {flags : Features} {f : Factory}
    (mem : f ∈ factories s flags) :
    f ≠ .immutable ∧ (s = .buffers → f = .buffer ∨ tracks f = true) := by
  have ok := (List.mem_filter.mp mem).2
  rw [selected,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1,fun eq => ?_⟩
  rcases ok.2 with (other | fixed) | tracking
  · rw [eq] at other;cases other
  · exact .inl fixed
  · exact .inr tracking

theorem nonempty (s : Selection) (flags : Features) : factories s flags ≠ [] := by
  obtain ⟨a,b,c⟩ := flags
  cases s <;> cases a <;> cases b <;> cases c <;> intro bad <;> cases bad

theorem largest {s : Selection} {flags : Features} {f : Factory} (mem : f ∈ factories s flags) :
    f ∈ factories s ⟨true,true,true⟩ := by
  refine List.mem_filter.mpr ⟨?_,(List.mem_filter.mp mem).2⟩
  cases f <;> decide

structure Extent where
  bytes : Nat
  limit : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

-- A failed resize retains the old buffer. An allocator may refuse
-- a permitted resize. The harness setup itself requires resources.
def Extent.resize (b : Extent) (size : Nat) (resources : Bool) : Bool × Extent :=
  if resources && decide (size ≤ b.limit) then (true,{b with bytes := size}) else (false,b)

theorem Extent.changed (b : Extent) (size : Nat) (resources : Bool) :
    ((b.resize size resources).1 = true ↔ resources = true ∧ size ≤ b.limit) ∧
    ((b.resize size resources).1 = false → (b.resize size resources).2 = b) ∧
    (b.resize size resources).2.limit = b.limit := by
  rw [resize]
  split
  · rename_i ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨⟨fun _ => ok,fun _ => rfl⟩,(fun bad => by cases bad),rfl⟩
  · rename_i no
    rw [Bool.and_eq_true,decide_eq_true_eq] at no
    exact ⟨⟨(fun bad => by cases bad),fun bad => False.elim (no bad)⟩,fun _ => rfl,rfl⟩

inductive Action where
  | allocate (size limit : Nat)
  | resize (size : Nat)
  | copyZeroes (size : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def perform : List Action → Extent → Option Extent
  | [], b => some b
  | .allocate n m :: rest, _ => if n ≤ m then perform rest ⟨n,m⟩ else none
  | .resize n :: rest, b =>
    if (b.resize n true).1 then perform rest (b.resize n true).2 else none
  | .copyZeroes n :: rest, b => if n ≤ b.bytes then perform rest b else none

-- The grown and shrunk helpers allocate and resize a scratch buffer
-- before creating the fixed source and the buffer ultimately returned.
def plan (n : Nat) : Factory → List Action
  | .resizable => [.allocate n (n*2)]
  | .grown =>
    [.allocate (n/2) n, .resize n, .allocate n n, .allocate (n/2) n, .resize n, .copyZeroes n]
  | .shrunk =>
    [.allocate (n*2) (n*2), .resize n, .allocate n n, .allocate (n*2) (n*2),
     .copyZeroes n, .resize n]
  | .immutable => []
  | _ => [.allocate n n]

def maximum (n : Nat) : Factory → Nat
  | .resizable | .shrunk => n*2
  | _ => n

theorem sized (n : Nat) (f : Factory) (mutable : f ≠ .immutable) :
    perform (plan n f) ⟨0,0⟩ = some ⟨n,maximum n f⟩ := by
  have grows : n ≤ n*2 := by rw [Nat.mul_two]; exact Nat.le_add_right _ _
  have half : n/2 ≤ n := by
    have bound := Nat.div_mul_le_self n 2
    rw [Nat.mul_two] at bound
    exact Nat.le_trans (Nat.le_add_right _ _) bound
  cases f
  case immutable => exact False.elim (mutable rfl)
  all_goals simp only [plan,perform,maximum,Extent.resize,half,grows,Nat.le_refl,
    decide_eq_true_eq.mpr,ite_true,Bool.and_self]

end JsProof.Test262.TypedArraySetup
