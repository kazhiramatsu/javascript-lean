import ObjectBoundChain
import ObjectBoundProperties
import ObjectConstructorRealm
import ObjectFunctionArguments
import ObjectArrayCreate

/-! A closed, single-realm chain of ordinary empty-argument binds.
The constructor stores new.target in a fresh outer variable, then
returns normally. The argument list for Reflect.construct is read
from a separate fresh array through CreateListFromArrayLike. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundNewTarget
open Objects
open Objects.BoundForward
open Objects.BoundProperties (ascii prototypeKey)
open Values (Text)

abbrev Store := Heap (Option ObjectId)
def root : ObjectId := 0
def functions : ObjectId := 1
def arrays : ObjectId := 2
def template : ObjectId := 3
def base : ObjectId := 4

def initial (name : Text) : Store :=
  { extra := none
    nodes := [{}, {prototype := some root}, {prototype := some root},
      {prototype := some root, properties := [
        (.string (ascii "constructor"),.data (.object base) true false true)]},
      {prototype := some functions, properties := [
        (BoundProperties.lengthKey,BoundProperties.length 0),
        (BoundProperties.nameKey,BoundProperties.name name),
        (prototypeKey,.data (.object template) true false false)]}] }

def label (name : Text) : Nat → Text
  | 0 => name
  | d+1 => BoundProperties.label (label name d)

def wrapper (name : Text) (d : Nat) :=
  BoundProperties.make (some functions) 0 0 (label name d)

def setup (name : Text) : Nat → Store
  | 0 => initial name
  | d+1 => ((setup name d).allocate (wrapper name d)).2

theorem size (name : Text) (d : Nat) : (setup name d).nodes.length = base+d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((setup name d).nodes ++ [_]).length = _
    rw [List.length_append,ih]
    rfl

theorem allocated (name : Text) (d : Nat) :
    let h := setup name d
    h.node (base+(d+1)) = none ∧ (setup name (d+1)).node (base+(d+1)) =
      some (wrapper name d) := by
  have pos : base+(d+1) = ((setup name d).allocate (wrapper name d)).1 :=
    (size name d).symm
  dsimp only
  rw [pos]
  exact ⟨Heap.allocate_fresh _ _,Heap.node_allocate _ _⟩

theorem chain_exists (name : Text) {k d : Nat} (inside : k < d) :
    (setup name d).node (base+(k+1)) = some (wrapper name k) := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero _ inside)
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ inside) with rfl | less
    · exact (allocated name k).2
    · exact Heap.allocate_preserves (ih less) _

def calls : Calls (Option ObjectId) := fun _ _ _ h => (.typeError,h)

-- Every bound function in this domain leads to the same base Realm.
def ops (h : Store) : ConstructorRealm.Ops (Option ObjectId) :=
  ⟨calls,fun _ => some ⟨root,functions⟩,h.nodes.length⟩

def recordTarget (h : Store) (n : ObjectId) : Store := {h with extra := some n}

def build : Build (Option ObjectId) := fun h callee args nt => do
  guard (callee == base && args.isEmpty)
  let (.normal i,t) ← ConstructorRealm.create (ops h) nt h | none
  return (.normal (BoundForward.baseResult i .undef),recordTarget t nt)

def route (d k : Nat) : ObjectId := if k ≤ d then base else base+k

theorem captured {d k i : Nat} {h t : Store}
    (ran : Chain.invoke base Chain.empty build d h [] (base+k) = some (.normal i,t)) :
    t.extra = some (route d k) ∧
    ∃ u, ConstructorRealm.Created (ops h) (route d k) h (.normal i,u) ∧
      t = recordTarget u (route d k) := by
  rw [Chain.route] at ran
  change (do
    let (.normal j,u) ← ConstructorRealm.create (ops h) (route d k) h | none
    some (Objects.Completion.normal j,recordTarget u (route d k))) = _ at ran
  obtain ⟨⟨result,u⟩,made,more⟩ := Assign.bind_some_iff.mp ran
  cases result with
  | normal j =>
    cases more
    exact ⟨rfl,u,ConstructorRealm.create_iff.mp made,rfl⟩
  | _ => cases more

end JsProof.Test262.BoundNewTarget
