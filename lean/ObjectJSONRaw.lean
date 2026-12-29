import ObjectIntegrityOrdinary
import ObjectJSONWriteLaws
import ObjectRules

/-! ECMA-262 (2026) §25.5.3. A fresh null-prototype object has one
own string key. Apply the ordinary property definition and integrity
rules before returning it. A private registry records the presence
of [[IsRawJSON]] separately from every visible property. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONRaw
open Values (Text)
open Integrity

abbrev Registry := List ObjectId
abbrev State := Heap Registry

def name : Text := [114,97,119,74,83,79,78]
def key : Key := .string name
def value (xs : Text) : Value := .primitive (.text xs)

def fields (xs : Text) : Properties.Fields :=
  {value := some (value xs),writable := some true,enumerable := some true,
    configurable := some true}

def initial (xs : Text) := ({} : Object).put key (.fresh (value xs))
def frozen (xs : Text) := protect .frozen (initial xs)

theorem data_created (xs : Text) : Properties.Applied {} key (fields xs) (initial xs) :=
  Properties.define_iff.mp rfl

theorem unique (xs : Text) : (initial xs).Unique :=
  Object.Unique.put (o := {}) (by exact List.Pairwise.nil) _ _

theorem shape (xs : Text) :
    (frozen xs).prototype = none ∧ (frozen xs).extensible = false ∧
    (frozen xs).ownKeys = [key] ∧
    (frozen xs).own key = some (.data (value xs) false true false) :=
  ⟨rfl,rfl,rfl,rfl⟩

def mark (s : State) : State := {s with extra := s.nodes.length :: s.extra}

def create (s : State) (xs : Text) : ObjectId × State :=
  (mark s).allocate (frozen xs)

private theorem changed_last (os : List Object) (x y : Object) :
    (os ++ [x]).set os.length y = os ++ [y] := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    change a :: (os ++ [x]).set os.length y = a :: (os ++ [y])
    rw [ih]

theorem finalize (s : State) (before after : Object) :
    (s.allocate before).2.setNode (s.allocate before).1 after = (s.allocate after).2 := by
  dsimp only [Heap.allocate,Heap.setNode]
  rw [changed_last]

theorem constructed (s : State) (xs : Text) :
    let (i,t) := create s xs
    let u := ((mark s).allocate (initial xs)).2
    Properties.Applied {} key (fields xs) (initial xs) ∧
    Runs ordinary u i (.set .frozen) (.normal true,t) ∧
    Runs ordinary t i (.check .frozen) (.normal true,t) := by
  have made := (mark s).node_allocate (initial xs)
  have result := run_set made (unique xs) .frozen
  rw [finalize] at result
  refine ⟨data_created xs, Integrity.run_iff.mp result, Integrity.run_iff.mp ?_⟩
  change run ordinary ((mark s).allocate (frozen xs)).2
    ((mark s).allocate (frozen xs)).1 (.check .frozen) = _
  rw [run_check ((mark s).node_allocate (frozen xs)) .frozen]
  rw [frozen,test_after]
  rfl

theorem created (s : State) (xs : Text) :
    let (i,t) := create s xs
    s.node i = none ∧ t.node i = some (frozen xs) ∧
    t.extra = i :: s.extra ∧ ∀ j old, s.node j = some old → t.node j = some old :=
  ⟨s.allocate_fresh (frozen xs),(mark s).node_allocate _,rfl,
    fun j old hit => Heap.allocate_preserves (h := mark s) (i := j) (o := old) hit _⟩

theorem observed {s : State} {i xs} (node : s.node i = some (frozen xs))
    (call : Calls Registry) (receiver : Value) :
    Get call s i key receiver 1 (.normal (value xs),s) := by
  apply Objects.get_iff.mpr
  rw [Objects.get,Objects.search,node]
  rfl

end JsProof.Objects.JSONRaw
