import Test262AsyncPromiseFinallyRun
import Test262PromiseLiftSpecies
import Test262GeneratorMetaRealm

/-!
Only one counter write is possible per source invocation. An observer stops on its first failing guard. A thrown Error and a Test262Error have separate representations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTail
open AsyncPromiseFinally (Constructor)
open Objects (ObjectId)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

structure InstanceCheck where
  derived : Bool
  expected : Bool
  deriving Repr, Lean.ToExpr

structure Increment where
  rejectedCounter : Bool
  abrupt : Bool
  deriving Repr, Lean.ToExpr

structure Guarded where
  rejectedCounter : Bool
  expected : Nat
  message : Values.Text
  deriving Repr, Lean.ToExpr

inductive Notice where
  | failed (message : Values.Text)
  | guarded (tests : List Guarded)
  deriving Repr, Lean.ToExpr

structure Siblings where
  yes : Increment
  no : Increment
  resolved : Notice
  rejected : Notice
  deriving Repr, Lean.ToExpr

inductive File where
  | cleanup (initial cleanup : Bool) (claims : List InstanceCheck)
  | siblings (initial : Bool) (body : Siblings)
  deriving Repr, Lean.ToExpr

def File.asynchronous : File → Bool
  | .cleanup .. => false
  | .siblings .. => true

def File.initial : File → Bool
  | .cleanup r .. | .siblings r .. => r

structure Counts where
  yes : Nat := 0
  no : Nat := 0
  deriving Repr, DecidableEq

def Counts.read (c : Counts) (rejected : Bool) :=
  if rejected then c.no else c.yes

def Counts.bump (c : Counts) (rejected : Bool) :=
  if rejected then {c with no := c.no+1} else {c with yes := c.yes+1}

def checkCounts (c : Counts) : List Guarded → Async.Value
  | [] => Async.undef
  | g :: more =>
    if c.read g.rejectedCounter == g.expected then checkCounts c more else .scalar (.text g.message)

def Notice.signal (c : Counts) : Notice → Async.Value
  | .failed msg => .scalar (.text msg)
  | .guarded xs => checkCounts c xs

structure Visit where
  source : Nat
  receiver : ObjectId
  result : Constructor
  deriving Repr, DecidableEq

structure State where
  core : AsyncPromiseFinally.State := {}
  visits : List Visit := []
  counts : Counts := {}
  errors : List Nat := []
  saved : Option Constructor := none
  observers : List (Nat × Bool) := []
  deriving Repr

def State.world (s : State) := s.core.world
def State.withCore (s : State) (next : AsyncPromiseFinally.State) := {s with core := next}

theorem count_effect (c : Counts) (rejected : Bool) :
    (c.bump rejected).read rejected = c.read rejected + 1 ∧
    (c.bump rejected).read (!rejected) = c.read (!rejected) := by
  cases rejected <;> exact ⟨rfl,rfl⟩

def guardsHold (c : Counts) : List Guarded → Prop
  | [] => True
  | g :: more => c.read g.rejectedCounter = g.expected ∧ guardsHold c more

theorem guarded_iff (c : Counts) (xs : List Guarded) :
    checkCounts c xs = Async.undef ↔ guardsHold c xs := by
  induction xs with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons g xs ih =>
    rw [checkCounts,guardsHold]
    split
    · rename_i h
      exact ⟨fun ok => ⟨Nat.eq_of_beq_eq_true h,ih.mp ok⟩,fun ok => ih.mpr ok.2⟩
    · rename_i h
      constructor
      · intro v; cases v
      · intro ok
        rw [ok.1] at h
        exact False.elim (h (Nat.beq_refl _))

end JsProof.Test262.PromiseTail
