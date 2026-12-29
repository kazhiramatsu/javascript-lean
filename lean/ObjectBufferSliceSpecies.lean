import ObjectBufferSlice
import ObjectSpeciesConstructor

/-!
Species selection through ordinary Get and Set, followed by Construct and buffer checks.
Admitted user constructors have no observable writes except the explicit resultBuffer assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Slice
open JsProof.Values
abbrev Store := Heap (Option ObjectId)

/-- Projection of the reachable keys. The private symbol at index 0 is @@species.
The optional extra slot holds the saved resultBuffer reference, if assigned. -/
def initial : Store :=
  ⟨[{prototype := some 2},
    {properties := [(.symbol 0,.accessor (some 7) none false true)]},
    {properties := [(SpeciesConstructor.ctorKey,.data (.object 1) true false true)]},
    {},{},{},{},{}],none⟩

def getter : Calls (Option ObjectId)
  | 7, receiver, [], h => (.normal receiver,h)
  | _, _, _, h => (.typeError,h)

def ops : SpeciesConstructor.Ops (Option ObjectId) :=
  ⟨1,0,getter,4,fun _ i => i == 1 || i == 4⟩

theorem pristine : SpeciesConstructor.Selected ops initial 0 (.normal 1,initial) :=
  SpeciesConstructor.custom (j := 1) (t := initial)
    (get_iff.mpr rfl) (get_iff.mpr rfl) rfl

inductive Place where
  | constructorKey | speciesKey
  deriving Repr, DecidableEq, Lean.ToExpr

def Place.base : Place → ObjectId
  | .constructorKey => 0
  | .speciesKey => 3

def Place.key : Place → Key
  | .constructorKey => SpeciesConstructor.ctorKey
  | .speciesKey => .symbol 0

def put (p : Place) (v : Value) (h : Store) : Option Store :=
  match set getter h p.base p.key v (.object p.base) 4 with
  | some (.normal true,t) => some t
  | _ => none

def Wrote (p : Place) (v : Value) (h t : Store) : Prop :=
  Set getter h p.base p.key v (.object p.base) 4 (.normal true,t)

theorem put_iff : put p v h = some t ↔ Wrote p v h t := by
  unfold Wrote put
  rw [set_iff]
  split
  · rename_i u eq
    rw [eq]
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
  · rename_i no
    exact ⟨(fun eq => nomatch eq), fun eq => False.elim (no t eq)⟩

inductive Body where
  | absent | source | plain
  | buffer (constant : Option Nat) (save : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def fixed (shared : Bool) (n : Nat) : Slots :=
  if shared then .shared n none else .array n none

def source (shared : Bool) (n : Nat) : Block :=
  ⟨0,0,some (fixed shared n)⟩

def allocate (h : Store) (shared : Bool) (n : Nat) (save : Bool) : Block × Store :=
  let (i,t) := h.allocate {prototype := some 2}
  (⟨i,i,some (fixed shared n)⟩,if save then {t with extra := some i} else t)

/-- Only intrinsic and admitted ordinary constructors can be reached.
Allocate the unused ordinary receiver before evaluating a body. Every
admitted body returns an object, replacing this receiver. -/
def construct (shared : Bool) (length count : Nat) (body : Body) (h : Store) :
    ObjectId → Option (Block × Store)
  | 1 => some (allocate h shared count false)
  | 4 =>
    let (_,t) := h.allocate {}
    match body with
    | .absent => none
    | .source => some (source shared length,t)
    | .plain =>
      let (i,u) := t.allocate {}
      some (⟨i,i,none⟩,u)
    | .buffer n save => some (allocate t shared (n.getD count) save)
  | _ => none

theorem saved (shared : Bool) (length count : Nat) (h : Store) (n : Option Nat) :
    ∃ dst t, construct shared length count (.buffer n true) h 4 = some (dst,t) ∧
      dst.slots = some (fixed shared (n.getD count)) ∧ t.extra = some dst.id :=
  ⟨_,_,rfl,rfl,rfl⟩

inductive Result where
  | selectionError
  | constructed (constructor : ObjectId) (destination : Block) (outcome : Decision)
  deriving Repr, DecidableEq, Lean.ToExpr

def invoke (shared : Bool) (length : Nat) (w : Window) (body : Body) (h : Store) :
    Option (Result × Store) :=
  match SpeciesConstructor.run ops h 0 with
  | some (.typeError,t) => some (.selectionError,t)
  | some (.normal c,t) => do
    let (b,u) ← construct shared length w.count body t c
    return (.constructed c b (post shared w (source shared length) b),u)
  | _ => none

inductive Invoked (shared : Bool) (length : Nat) (w : Window) (body : Body) (h : Store) :
    Result × Store → Prop where
  | failed : SpeciesConstructor.Selected ops h 0 (.typeError,t) →
      Invoked shared length w body h (.selectionError,t)
  | built : SpeciesConstructor.Selected ops h 0 (.normal c,t) →
      construct shared length w.count body t c = some (b,u) →
      post shared w (source shared length) b = d →
      Invoked shared length w body h (.constructed c b d,u)

theorem invoke_iff : invoke shared length w body h = some out ↔
    Invoked shared length w body h out := by
  constructor
  · intro eq
    unfold invoke at eq
    split at eq
    · rename_i selected
      cases eq
      exact .failed (SpeciesConstructor.run_iff.mp selected)
    · rename_i c t selected
      cases made : construct shared length w.count body t c with
      | none => rw [made] at eq; cases eq
      | some p =>
        obtain ⟨b,u⟩ := p
        rw [made] at eq
        cases eq
        exact .built (SpeciesConstructor.run_iff.mp selected) made rfl
    · cases eq
  · intro r
    cases r with
    | failed selected => rw [invoke,SpeciesConstructor.run_iff.mpr selected]
    | built selected made correct =>
      cases correct
      rw [invoke,SpeciesConstructor.run_iff.mpr selected]
      simp only [made]
      rfl


theorem allocated (shared : Bool) (length : Nat) (w : Window) (h : Store)
    (fits : w.count ≤ length - w.first) (valid : 0 < h.nodes.length) :
    post shared w (source shared length) (allocate h shared w.count false).1 = .ready w.count := by
  have no : (0 == h.nodes.length) = false := by
    cases eq : 0 == h.nodes.length
    · rfl
    · exact False.elim (Nat.ne_of_lt valid (Nat.eq_of_beq_eq_true eq))
  cases shared
  · exact (shrunk (Nat.ne_of_lt valid) (Nat.le_refl _) 0 h.nodes.length).trans
      (congrArg Decision.ready (Nat.min_eq_left fits))
  · have neq : (0 == h.nodes.length) ≠ true := by rw [no];intro h;cases h
    change (if (0 == h.nodes.length) then Decision.refuse .sameData else
      if w.count < w.count then .refuse .short else .ready w.count) = _
    rw [ite_eq_right neq]
    exact ite_eq_right (Nat.lt_irrefl _)

theorem default_result (shared : Bool) (length : Nat) (start : Number) (stop : Option Number) :
    let w := interval length start stop
    let (b,t) := allocate initial shared w.count false
    Invoked shared length w .absent initial (.constructed 1 b (.ready w.count),t) :=
  .built pristine rfl (allocated shared length _ _ (bounded length start stop).2 (by decide))

end JsProof.Objects.Buffers.Slice
