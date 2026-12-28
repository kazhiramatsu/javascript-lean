import Test262DescriptorSteps
import Test262BoundInvocationTerms

/-! Keep a concrete Array.prototype in a fresh descriptor realm.
The parent of that array is the unchanged Object.prototype. Child
array literals use CreateDataProperty and can therefore shadow an
inherited accessor or non-writable element. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayShadow
open Objects
open DescriptorScripts (V Store State Scalar Action)
abbrev Term := DescriptorScripts.Expr
abbrev Result := Outcome State V

def intrinsic := "<Array.prototype>"
def arrayProto : ObjectId := 1

def initial : Store :=
  let h := DescriptorScripts.fresh
  let (i,t) := h.allocate (Arrays.build (some DescriptorScripts.root) 0 [])
  DescriptorScripts.bindName { t with extra := { t.extra with arrays := [i] } }
    intrinsic (.object i)

theorem initial_binding : DescriptorScripts.lookup initial intrinsic = some (.object arrayProto) ∧
    initial.node arrayProto = some (Arrays.build (some DescriptorScripts.root) 0 []) ∧
    initial.extra.arrays = [arrayProto] := by exact ⟨rfl,rfl,rfl⟩

inductive Initializer where
  | array (items : List (Option Scalar))
  | record (rhs : Term)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (name : String) (rhs : Initializer)
  | act (a : Action)
  deriving Repr, Lean.ToExpr

def register (h : Store) (x : String) (o : Object) : Store :=
  let (i,t) := h.allocate o
  DescriptorScripts.bindName
    { t with extra := { t.extra with arrays := i :: t.extra.arrays } } x (.object i)

def init (h : Store) (x : String) : Initializer → Option Store
  | .array items => do
    let cells ← items.mapM DescriptorScripts.arrayCell
    let obj ← Arrays.literal (some arrayProto) cells
    return register h x obj
  | .record rhs => do
    let (v,t) ← DescriptorScripts.checkValue h rhs
    return DescriptorScripts.bindName t x v

def dispatch (strict : Bool) (h : Store) : Command → Option Result
  | .act a => DescriptorScripts.perform strict h a
  | .declare x rhs => do return (.normal .undef,← init h x rhs)

inductive Does (strict : Bool) (h : Store) : Command → Result → Prop where
  | action {a r} : DescriptorScripts.perform strict h a = some r → Does strict h (.act a) r
  | record {e v t x} : DescriptorScripts.checkValue h e = some (v,t) →
      Does strict h (.declare x (.record e)) (.normal .undef,DescriptorScripts.bindName t x v)
  | array {items : List (Option Scalar)} {cells o x} : items.mapM DescriptorScripts.arrayCell = some cells →
      Arrays.literal (some arrayProto) cells = some o →
      Does strict h (.declare x (.array items)) (.normal .undef,register h x o)

theorem dispatch_iff {strict h cmd r} :
    dispatch strict h cmd = some r ↔ Does strict h cmd r := by
  constructor
  · cases cmd with
    | act a => exact Does.action
    | declare x rhs =>
      intro yes
      rw [dispatch] at yes
      obtain ⟨s,built,done⟩ := Assign.bind_some_iff.mp yes
      cases done
      cases rhs with
      | record e =>
        rw [init] at built
        obtain ⟨⟨v,t⟩,ran,eq⟩ := Assign.bind_some_iff.mp built
        cases eq
        exact .record ran
      | array items =>
        rw [init] at built
        obtain ⟨cells,parsed,rest⟩ := Assign.bind_some_iff.mp built
        obtain ⟨o,made,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact .array parsed made
  · intro yes
    cases yes with
    | action ran => exact ran
    | record hit => rw [dispatch,init,hit];rfl
    | array hit made =>
      rw [dispatch,init,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [made];rfl

theorem fresh_child {h : Store} {parent : Object}
    (hit : h.node arrayProto = some parent) (x : String) (o : Object) :
    let s := register h x o
    DescriptorScripts.lookup s x = some (.object h.nodes.length) ∧
      s.node arrayProto = some parent ∧ s.node h.nodes.length = some o ∧
      h.nodes.length ≠ arrayProto := by
  refine ⟨?_,Heap.allocate_preserves hit o,Heap.node_allocate h o,?_⟩
  · change List.lookup x ((x,Objects.Value.object h.nodes.length)::h.extra.locals) = _
    have eq : (x == x) = true := show decide (x = x) = true from decide_eq_true rfl
    rw [List.lookup,eq]
  · exact Nat.ne_of_gt (Heap.node_lt hit)

end JsProof.Test262.ArrayShadow
