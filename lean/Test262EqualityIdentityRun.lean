import Test262EqualityIdentityFresh
import Test262EqualityIdentitySymbol

/-!
The two variables acquire the same fresh reference through the ordered writes x = {} and y = x. Constructor expressions allocate left to right. The read-only symbol branch can be transported to an arbitrary earlier allocation history by arbitrary_history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityIdentity
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object SymbolId)
open AnnexProperty (allowed permit)

structure Store where
  heap : ObjectBox.World
  x : Option ObjectId
  y : Option ObjectId

def empty : Store := ⟨ObjectBox.initial,none,none⟩
def plain := Objects.Boxing.blank ObjectBox.realm.objectPrototype

def assign (s : Store) : Store :=
  let (i,t) := s.heap.allocate plain
  let afterX : Store := ⟨t,some i,s.y⟩
  {afterX with y := afterX.x}

inductive Operand where
  | x | y
  | new (ctor : Constructor)
  deriving Lean.ToExpr

def eval (s : Store) : Operand → Option (ObjectId × Store)
  | .x => do pure (← s.x,s)
  | .y => do pure (← s.y,s)
  | .new ctor => do
    let (i,h) ← build s.heap ctor
    pure (i,{s with heap := h})

inductive Evaluated (s : Store) : Operand → ObjectId × Store → Prop where
  | x : s.x = some i → Evaluated s .x (i,s)
  | y : s.y = some i → Evaluated s .y (i,s)
  | new : Built s.heap c (i,h) → Evaluated s (.new c) (i,{s with heap := h})

theorem eval_iff : eval s x = some out ↔ Evaluated s x out := by
  constructor
  · intro ok
    cases x with
    | x => obtain ⟨_,hit,last⟩ := unpack ok; cases last; exact .x hit
    | y => obtain ⟨_,hit,last⟩ := unpack ok; cases last; exact .y hit
    | new =>
      obtain ⟨⟨_,_⟩,made,last⟩ := unpack ok
      cases last; exact .new (build_iff.mp made)
  · intro ok
    cases ok with
    | x hit | y hit => exact repack hit rfl
    | new made => exact repack (build_iff.mpr made) rfl

inductive Statement where
  | share
  | compare (left : Operand) (op : Operator) (right : Operand) (expected : Bool)
  deriving Lean.ToExpr

def step (s : Store) : Statement → Option Store
  | .share => some (assign s)
  | .compare a op b expected => do
    let (i,t) ← eval s a
    let (j,u) ← eval t b
    guard (op.answer i j = expected)
    pure u

inductive Step (s : Store) : Statement → Store → Prop where
  | share : Step s .share (assign s)
  | compare : Evaluated s left (i,t) → Evaluated t right (j,u) →
      Evaluates op (.object i) (.object j) expected →
      Step s (.compare left op right expected) u

theorem step_iff : step s cmd = some t ↔ Step s cmd t := by
  constructor
  · intro ok
    cases cmd with
    | share => cases ok; exact .share
    | compare =>
      obtain ⟨⟨_,_⟩,left,more⟩ := unpack ok
      obtain ⟨⟨_,_⟩,right,more⟩ := unpack more
      obtain ⟨_,eq,last⟩ := unpack more
      cases last
      exact .compare (eval_iff.mp left) (eval_iff.mp right) (object_iff.mpr (allowed eq))
  · intro ok
    cases ok with
    | share => rfl
    | compare left right eq =>
      exact repack (eval_iff.mpr left) (repack (eval_iff.mpr right)
        (repack (permit (object_iff.mp eq)) rfl))

theorem alias_after_assign (s : Store) (op : Operator) :
    ∃ i, s.heap.node i = none ∧ (assign s).heap.node i = some plain ∧
      (assign s).x = some i ∧ (assign s).y = some i ∧
      Step (assign s) (.compare .x op .y (!op.negative)) (assign s) :=
  ⟨_,s.heap.allocate_fresh plain,s.heap.node_allocate plain,rfl,rfl,
    .compare (.x rfl) (.y rfl) (object_iff.mpr (alias ..))⟩

theorem new_new (ok : Step s (.compare (.new x) op (.new y) b) u) :
    b = op.negative ∧ u.x = s.x ∧ u.y = s.y := by
  cases ok with
  | compare first second eq =>
    cases first with
    | new left =>
      cases second with
      | new right => exact ⟨eq.unique (fresh_pair left right op),rfl,rfl⟩

def drive (s : Store) : List Statement → Option Store
  | [] => some s
  | stmt::xs => do drive (← step s stmt) xs

inductive Steps : Store → List Statement → Store → Prop where
  | nil : Steps s [] s
  | cons : Step s stmt t → Steps t xs u → Steps s (stmt::xs) u

theorem drive_iff : drive s xs = some t ↔ Steps s xs t := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil => cases ok; exact .nil
    | cons stmt xs ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .cons (step_iff.mp first) (ih rest)
  · intro steps
    induction steps with
    | nil => rfl
    | cons first _ ih => exact repack (step_iff.mpr first) ih

inductive Program where
  | wrappers (xs : List Statement)
  | symbols (a b : Text) (qs : List Assertion)
  deriving Lean.ToExpr

inductive ResultState where
  | wrappers (s : Store)
  | symbols (p : SymbolsPair)

def run (_mode : Bool) : Program → Option ResultState
  | .wrappers xs => do pure (.wrappers (← drive empty xs))
  | .symbols a b qs => do
    let pair := issue [] [] a b
    guard (qs.all (equalSymbols pair))
    pure (.symbols pair)

inductive Runs (_mode : Bool) : Program → ResultState → Prop where
  | wrappers : Steps empty xs s → Runs _mode (.wrappers xs) (.wrappers s)
  | symbols : AllSymbols (issue [] [] a b) qs →
      Runs _mode (.symbols a b qs) (.symbols (issue [] [] a b))

theorem run_iff : run mode p = some out ↔ Runs mode p out := by
  constructor
  · intro ok
    cases p with
    | wrappers =>
      obtain ⟨_,hit,last⟩ := unpack ok
      cases last; exact .wrappers (drive_iff.mp hit)
    | symbols =>
      obtain ⟨_,hit,last⟩ := unpack ok
      cases last; exact .symbols (symbols_iff.mp (allowed hit))
  · intro ok
    cases ok with
    | wrappers hit => exact repack (drive_iff.mpr hit) rfl
    | symbols hit => exact repack (permit (symbols_iff.mpr hit)) rfl

theorem deterministic (a : Runs mode p first) (b : Runs other p second) : first = second :=
  Option.some.inj ((run_iff.mpr a).symm.trans ((run_iff (mode:=other)).mpr b))

end JsProof.Test262.EqualityIdentity
