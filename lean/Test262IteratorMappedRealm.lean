import Test262IteratorMappedIndex

/-! Resolve the identity of the named array independently of the
array used for values(). Distinct equal literals still allocate two
objects. push uses the shared append edit plan on the named array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorMapped
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell arrayProto valuesFn)
open IteratorPlan (hidden staticRead static_get)
open IteratorQuota (number)
open Iteration

def pushId := IteratorCrossBrand.initial.nodes.length
def mapperId := pushId + 1

def initial : Memory :=
  let p := (IteratorTrace.arrayObject.put (key "values") (hidden valuesFn)).put (key "push") (hidden pushId)
  let h := IteratorCrossBrand.initial.setNode arrayProto p
  ((h.allocate IteratorShape.ordinaryFunction).2.allocate IteratorShape.ordinaryFunction).2

def Read (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  ∀ ops : Calls Cell, Get ops h i k (.object i) h.nodes.length (.normal v,h)

def literal (h : Memory) (xs : List Nat) : Option (ObjectId × Memory) := do
  let a ← Arrays.literal (some arrayProto) (xs.map fun n => some (number n))
  return h.allocate a

def Literal (h : Memory) (xs : List Nat) (i : ObjectId) (t : Memory) := ∃ a,
  Arrays.literal (some arrayProto) (xs.map fun n => some (number n)) = some a ∧
  h.allocate a = (i,t)

theorem allocated {h xs i t} (ok : literal h xs = some (i,t)) : Literal h xs i t := by
  obtain ⟨a,array,made⟩ := Assign.bind_some_iff.mp ok
  exact ⟨a,array,Option.some.inj made⟩

def push (h : Memory) (a : ObjectId) (xs : List V) : Option Memory := do
  guard (decide (staticRead h a (key "push") = some (.object pushId)))
  Append.push h a xs

def Pushed (h : Memory) (a : ObjectId) (xs : List V) (t : Memory) :=
  Read h a (key "push") (.object pushId) ∧ ∃ o n,
    h.node a = some o ∧ Arrays.lengthOf o = some (n,true) ∧ n+xs.length ≤ Arrays.maxLength ∧
    Append.Executes h (ArrayEnds.insert a n n xs).script t

theorem pushed {h a xs t} (ok : push h a xs = some t) : Pushed h a xs t := by
  obtain ⟨_,got,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨static_get (of_decide_eq_true (guarded got)),Append.plan ran⟩

inductive Source where
  | plain (xs : List Nat)
  | named (xs : List Nat)
  | separate (first second : List Nat)
  | counter (start limit : Nat)
  deriving Repr, Lean.ToExpr

structure Base where
  named : Option ObjectId
  source : ObjectId
  limit : Option Nat
  deriving Repr, Lean.ToExpr

def openArray (h : Memory) (a : ObjectId) (name : Option ObjectId) : Option (Base × Memory) := do
  guard (decide (staticRead h a (key "values") = some (.object valuesFn)))
  let (i,t) := h.allocate {prototype := some IteratorStream.listProto}
  return (⟨name,i,none⟩,store i (Iteration.Indexed.start t a .value))

def Opened (h : Memory) (a : ObjectId) (name : Option ObjectId) (b : Base) (v : Memory) :=
  Read h a (key "values") (.object valuesFn) ∧ ∃ i t,
    h.allocate {prototype := some IteratorStream.listProto} = (i,t) ∧ b = ⟨name,i,none⟩ ∧
    v = store i (Iteration.Indexed.start t a .value) ∧ load i v = some ⟨some a,.value,0⟩

theorem opened {h a name b v} (ok : openArray h a name = some (b,v)) : Opened h a name b v := by
  obtain ⟨_,got,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨static_get (of_decide_eq_true (guarded got)),_,_,rfl,rfl,rfl,restored _ _⟩

def object (n : Nat) : Object := {prototype := some IteratorTrace.root,properties :=
  [(Keyed.Constructor.nextKey,.fresh (.object IteratorInputs.userNext)),
   (IteratorResult.valueKey,.fresh (number n))]}

def prepare (h : Memory) : Source → Option (Base × Memory)
  | .plain xs => do
    let (i,t) ← literal h xs
    openArray t i none
  | .named xs => do
    let (i,t) ← literal h xs
    openArray t i (some i)
  | .separate xs ys => do
    let (i,t) ← literal h xs
    let (j,u) ← literal t ys
    openArray u j (some i)
  | .counter n limit => do
    let (i,t) := h.allocate (object n)
    let (.normal true,u) ← Prototypes.set t i (some IteratorPlan.iterProto) | none
    return (⟨none,i,some limit⟩,u)

inductive Prepared (h : Memory) : Source → Base → Memory → Prop where
  | plain : Literal h xs i t → Opened t i none b v → Prepared h (.plain xs) b v
  | named : Literal h xs i t → Opened t i (some i) b v → Prepared h (.named xs) b v
  | separate : Literal h xs i t → Literal t ys j u → i ≠ j → Opened u j (some i) b v →
      Prepared h (.separate xs ys) b v
  | counter : h.allocate (object n) = (i,t) →
      Prototypes.Modified t i (some IteratorPlan.iterProto) (.normal true,u) →
      Prepared h (.counter n limit) ⟨none,i,some limit⟩ u

theorem different_allocations {h xs i t ys j u} (a : Literal h xs i t) (b : Literal t ys j u) : i ≠ j := by
  obtain ⟨x,_,allocated⟩ := a
  obtain ⟨y,_,fresh⟩ := b
  cases allocated
  cases fresh
  change h.nodes.length ≠ (h.nodes ++ [x]).length
  rw [List.length_append]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem prepared {h s b v} (ok : prepare h s = some (b,v)) : Prepared h s b v := by
  cases s with
  | plain =>
    rw [prepare] at ok
    obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    exact .plain (allocated made) (opened rest)
  | named =>
    rw [prepare] at ok
    obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    exact .named (allocated made) (opened rest)
  | separate =>
    rw [prepare] at ok
    obtain ⟨⟨_,_⟩,a,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,b,rest⟩ := Assign.bind_some_iff.mp rest
    exact .separate (allocated a) (allocated b) (different_allocations (allocated a) (allocated b)) (opened rest)
  | counter =>
    rw [prepare] at ok
    obtain ⟨_,change_,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq => cases eq; cases rest; exact .counter rfl (Prototypes.set_sound change_)
    · cases rest

end JsProof.Test262.IteratorMapped
