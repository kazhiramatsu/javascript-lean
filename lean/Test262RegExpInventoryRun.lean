import Test262RegExpInventoryEntry

/-! Attribute tests evaluate ordinary reads and prototype-aware
membership separately. Iteration threads descriptor allocations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpInventory
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open IntrinsicOwn (Part Fresh Reads getOwnDescriptor)
open RegExpFlags (Flag)
open RegExpLiveCursor (safe)
open StringFlags (prototype reading)
open RegExpMatch (resolve Resolved resolved)

inductive Probe where
  | read (p : Part) (b : Bool)
  | inside (p : Part) (b : Bool)
  deriving Lean.ToExpr

structure Program where
  entries : List Target
  probes : List Probe
  deriving Lean.ToExpr

def probe (h : World) (i : ObjectId) : Probe → Bool
  | .read p b =>
    match StringMutation.read h i p.key with
    | some (v,_) => decide (v = .primitive (.flag b))
    | none => false
  | .inside p b =>
    match search h i p.key 3 with
    | some hit => decide (hit.isSome = b)
    | none => false

def Observed (h : World) (i : ObjectId) : Probe → Prop
  | .read p b => Get StringScripts.getter h i p.key (.object i) 3
      (.normal (.primitive (.flag b)),h)
  | .inside p b => ∃ hit, Search h i p.key 3 hit ∧ hit.isSome = b

theorem observed (ok : probe h i p = true) : Observed h i p := by
  cases p with
  | read p b =>
    rw [probe] at ok
    split at ok
    next d t result =>
      have same := RegExpExecReuse.preserved result
      have val := of_decide_eq_true ok
      subst t d
      exact StringMutation.read_iff.mp result
    next => cases ok
  | inside p b =>
    rw [probe] at ok
    split at ok
    next result => exact ⟨_,search_iff.mpr result,of_decide_eq_true ok⟩
    next => cases ok

def run (ps : List Probe) : World → List Target → Option World
  | h,[] => some h
  | h,x :: xs => do
    let (j,t) ← extract h x
    if ps.all (probe t j) then run ps t xs else none

inductive Ran (ps : List Probe) : World → List Target → World → Prop
  | done : Ran ps h [] h
  | more : Extracted h x j t → (∀ p ∈ ps, Observed t j p) →
      Ran ps t xs u → Ran ps h (x :: xs) u

theorem group {ps : List Probe} (all : ps.all (probe h i) = true) :
    ∀ p ∈ ps, Observed h i p := by
  induction ps with
  | nil => intro p mem;cases mem
  | cons p ps ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp all
    intro q mem
    cases mem with
    | head => exact observed a
    | tail _ sub => exact ih b q sub

theorem ran (ok : run ps h xs = some t) : Ran ps h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons x xs ih =>
    obtain ⟨⟨j,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
    dsimp only at ok
    split at ok
    next good =>
      exact .more (extracted made) (group good) (ih ok)
    next => cases ok

theorem retained (ok : Ran ps h xs t) (node : h.node i = some o) : t.node i = some o := by
  induction ok with
  | done => exact node
  | more made _ _ ih => exact ih (made.fresh.preserves node)

def check (p : Program) := (run p.probes RegExpSource.initial.heap p.entries).isSome

def Verified (p : Program) := ∃ t, Ran p.probes RegExpSource.initial.heap p.entries t ∧
  ∀ i o, RegExpSource.initial.heap.node i = some o → t.node i = some o

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases eq : run p.probes RegExpSource.initial.heap p.entries with
  | none => rw [eq] at ok;cases ok
  | some t => exact ⟨t,ran eq,fun _ _ node => retained (ran eq) node⟩

end JsProof.Test262.RegExpInventory
