import Test262AtomicLockFreeInputs

/-!
A state stores the symbolic answers captured at declaration time. A later operation advances the query position. Universal equality of two observations is reflected by symbolic equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

inductive Slot where
  | one | two | four | eight | observed
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Expr where
  | query (v : Input)
  | saved (s : Slot)
  | typeOf (s : Slot)
  | text (s : Text)
  | flag (b : Bool)
  deriving Lean.ToExpr, Repr

inductive Command where
  | assign (s : Slot) (v : Input)
  | discard (s : Slot)
  | compare (l r : Expr) (label : Text)
  deriving Lean.ToExpr, Repr

inductive Symbolic where
  | answer (b : Answer)
  | text (s : Text)
  deriving Repr, DecidableEq

def Symbolic.actual (a : Agent) : Symbolic → Values.Datum
  | .answer b => .flag (b.atAgent a)
  | .text s => .text s

theorem Symbolic.complete {x y : Symbolic} :
    x = y ↔ ∀ a, x.actual a = y.actual a := by
  constructor
  · intro same a; rw [same]
  · intro all
    have one := all (fun _ => false)
    cases x with
    | answer x =>
      cases y with
      | answer y =>
        exact congrArg Symbolic.answer (Answer.complete.mpr (fun a => Values.Datum.flag.inj (all a)))
      | text => cases one
    | text =>
      cases y with
      | answer => cases one
      | text => exact congrArg Symbolic.text (Values.Datum.text.inj one)

structure State where
  slots : Slot → Option Answer := fun _ => none
  position : Nat := 0

def State.set (s : State) (k : Slot) (v : Option Answer) : State :=
  {s with slots := fun j => if j = k then v else s.slots j}

theorem State.here (s : State) : (s.set k v).slots k = v :=
  ite_eq_left rfl

theorem State.away (s : State) (diff : j ≠ k) : (s.set k v).slots j = s.slots j :=
  ite_eq_right diff

def query (stable : Bool) (s : State) (x : Input) : Option (Answer × State) := do
  let n ← x.value
  pure (answer stable s.position n,{s with position := s.position+1})

theorem queried (ran : query stable s x = some (a,t)) :
    ∃ n, x.value = some n ∧ a = lookup stable s.position (truncate n) ∧
      t = {s with position := s.position+1} := by
  obtain ⟨n,read,done⟩ := unpack ran
  cases done
  exact ⟨n,read,rfl,rfl⟩

def evaluate (stable : Bool) (s : State) : Expr → Option (Symbolic × State)
  | .query x => do
    let (a,t) ← query stable s x
    pure (.answer a,t)
  | .saved k => do pure (.answer (← s.slots k),s)
  | .typeOf k => do
    let _ ← s.slots k
    pure (.text (ascii "boolean"),s)
  | .text t => some (.text t,s)
  | .flag b => some (.answer (.fixed b),s)

structure Comparison where
  left : Symbolic
  right : Symbolic
  label : Text

def Comparison.equal (p : Comparison) : Bool := decide (p.left = p.right)

def Comparison.holds (a : Agent) (p : Comparison) := p.left.actual a = p.right.actual a

theorem Comparison.valid {p : Comparison} :
    p.equal = true ↔ ∀ a, p.holds a :=
  ⟨fun ok => Symbolic.complete.mp (of_decide_eq_true ok),
    fun all => decide_eq_true (Symbolic.complete.mpr all)⟩

def execute (stable : Bool) : State → List Command → Option (List Comparison × State)
  | s,[] => some ([],s)
  | s,.assign k x::xs => do
    let (a,s) ← query stable s x
    execute stable (s.set k (some a)) xs
  | s,.discard k::xs => execute stable (s.set k none) xs
  | s,.compare l r msg::xs => do
    let (left,t) ← evaluate stable s l
    let (right,u) ← evaluate stable t r
    let (rest,v) ← execute stable u xs
    pure (⟨left,right,msg⟩::rest,v)

inductive Executed (stable : Bool) : State → List Command → List Comparison → State → Prop where
  | nil : Executed stable s [] [] s
  | assign : query stable s x = some (a,t) →
      Executed stable (t.set k (some a)) xs rest v → Executed stable s (.assign k x::xs) rest v
  | discard : Executed stable (s.set k none) xs rest v → Executed stable s (.discard k::xs) rest v
  | compare : evaluate stable s l = some (left,t) → evaluate stable t r = some (right,u) →
      Executed stable u xs rest v →
      Executed stable s (.compare l r msg::xs) (⟨left,right,msg⟩::rest) v

theorem executed_iff : execute stable s code = some (log,out) ↔ Executed stable s code log out := by
  constructor
  · induction code generalizing s log with
    | nil => intro ok; cases ok; exact .nil
    | cons x xs ih =>
      intro ok
      cases x with
      | assign =>
        obtain ⟨⟨_,_⟩,ok,rest⟩ := unpack ok
        exact .assign ok (ih rest)
      | discard => exact .discard (ih ok)
      | compare =>
        obtain ⟨⟨_,_⟩,left,rest⟩ := unpack ok
        obtain ⟨⟨_,_⟩,right,rest⟩ := unpack rest
        obtain ⟨⟨_,_⟩,ran,done⟩ := unpack rest
        cases done
        exact .compare left right (ih ran)
  · intro ok
    induction ok with
    | nil => rfl
    | assign stored _ ih => exact repack stored ih
    | discard _ ih => exact ih
    | compare left right _ ih => exact repack left (repack right (repack ih rfl))

theorem Executed.unique (a : Executed stable s code xs t)
    (b : Executed stable s code ys u) : xs = ys ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((executed_iff.mpr a).symm.trans (executed_iff.mpr b)))

end JsProof.Test262.AtomicLockFree
