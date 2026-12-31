import Test262ArgumentOwnAttributesQuery

/-! The source reader keeps all observations of a descriptor together and bars cross-group references. A fresh frame and a fresh descriptor snapshot can therefore be projected locally. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open ArgumentScripts (Frame)

structure Group where
  name : Text
  queries : List Query
  deriving Lean.ToExpr

structure Block where
  call : Invocation
  probes : List Probe
  groups : List Group
  deriving Lean.ToExpr

abbrev Program := List Block

def every {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x::xs => f x && every f xs

theorem every_member {α : Type} {f : α → Bool} {xs : List α} (ok : every f xs = true) :
    ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => intro _ h;cases h
  | cons _ _ ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro _ h
    cases h with
    | head => exact a
    | tail _ h => exact ih b _ h

def group (m : Frame) (g : Group) : Bool :=
  match observe m g.name with
  | none => false
  | some shot => every (fun q => decide (query m shot q = some true)) g.queries

theorem grouped {m g} (ok : group m g = true) :
    ∃ shot, Observed m g.name shot ∧ ∀ q ∈ g.queries, Passed m shot q := by
  unfold group at ok
  cases h : observe m g.name with
  | none => rw [h] at ok;cases ok
  | some shot =>
    rw [h] at ok
    exact ⟨shot,observed h,fun _ mem => passed (of_decide_eq_true (every_member ok _ mem))⟩

def run (b : Block) : Option Bool := do
  let v ← DescriptorScripts.scalarValue (.constant (.whole false b.call.left))
  let w ← DescriptorScripts.scalarValue (.constant (.whole false b.call.right))
  let m := frame b.call v w
  let xs ← listNames m
  return every (probe xs) b.probes && every (group m) b.groups

def Block.Valid (b : Block) : Prop :=
  ∃ v w xs, let m := frame b.call v w
    ArgumentScripts.Entered b.call.strict (source b.call) m ∧
    m.links = [] ∧ DescriptorScripts.lookup m.heap "arguments" = some (.object m.id) ∧
    Enumerated m xs ∧
    (∀ p ∈ b.probes, ∃ k, First (.primitive (.text p.name)) 0 xs k ∧
      nonnegative (ArraySearch.answer .indexOf k) = p.present) ∧
    ∀ g ∈ b.groups, ∃ shot, Observed m g.name shot ∧ ∀ q ∈ g.queries, Passed m shot q

theorem valid {b} (ok : run b = some true) : b.Valid := by
  unfold run at ok
  obtain ⟨v,a,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,c,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨xs,d,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨ps,gs⟩ := Bool.and_eq_true_iff.mp (Option.some.inj r)
  obtain ⟨links,_,bound,_⟩ := roots b.call v w
  exact ⟨v,w,xs,entered b.call a c,links,bound,enumeration d,
    fun _ mem => probed (every_member ps _ mem),fun _ mem => grouped (every_member gs _ mem)⟩

end JsProof.Test262.ArgumentOwnAttributes
