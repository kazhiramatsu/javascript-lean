import ObjectArrayLiteralIterator
import ObjectAssignmentClose

/-!
ArrayBindingPattern with two elements. Perform exactly two live pulls. The pristine Array iterator has no return method, so a normal IteratorClose preserves the heap without asking for the terminal result. The cursor prototype projection retains only the return lookup chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.BindPair
open Iteration.Indexed (World start advance emit plain Step)
open Iteration Assignment
open ArrayJoin.Dense (array)
open IteratorResult (doneKey valueKey)

variable {S : Type} {h t : Heap S} {i j : ObjectId} {x y v : Value}

def cursor : Object := {prototype:=some 2}
def proto : Object := {prototype:=some 1}
def parent : Object := {prototype:=some 0}

structure Chain (h : Heap S) : Prop where
  root : h.node 0 = some {}
  parentNode : h.node 1 = some parent
  protoNode : h.node 2 = some proto

theorem closed (chain : Chain h) (node : h.node j = some cursor) (room : 4 ≤ h.nodes.length)
    (hooks : Closing.Hooks S) :
    Closing.Closed hooks h j (.normal ()) (.normal (),h) := by
  have miss : Search h j Closing.returnKey 4 none := .parent node rfl rfl
    (.parent chain.protoNode rfl rfl (.parent chain.parentNode rfl rfl
      (.missing chain.root rfl rfl)))
  exact ⟨_,⟨_,miss.mono room,.absent⟩,rfl⟩

def active (h : Heap S) (i k : Nat) : World S := ⟨h,⟨some i,.value,k⟩⟩
def after (h : Heap S) (v : Value) := (h.allocate (IteratorResult.object 0 v false)).2

structure Pull (h : Heap S) (i k : Nat) (v : Value) (t : Heap S) : Prop where
  next : Step (plain ⟨0,1⟩) (active h i k) (h.nodes.length,active t i (k+1))
  alive : Indexed.read t h.nodes.length doneKey = some (.primitive (.flag false))
  value : Indexed.read t h.nodes.length valueKey = some v
  retained : ∀ a o, h.node a = some o → t.node a = some o

theorem pull {k : Nat} (atPair : h.node i = some (array id [x,y]))
    (small : k < 2) (field : (array id [x,y]).own (Assign.indexKey k) = some (.fresh v)) :
    Pull h i k v (after h v) := by
  have check : (array id [x,y]).own Assign.lengthKey = some (Arrays.lengthDesc 2 true) := rfl
  have size := Indexed.Literal.length atPair check (by decide)
  have result : (after h v).node h.nodes.length = some (IteratorResult.object 0 v false) :=
    h.node_allocate _
  refine ⟨?_,Indexed.Literal.read_data result (w:=true) (e:=true) (c:=true) rfl,
    Indexed.Literal.read_data result (w:=true) (e:=true) (c:=true) rfl,
    fun _ _ old => Heap.allocate_preserves old _⟩
  have len : (plain ⟨0,1⟩).length (active h i k) i = some (2,active h i k) := by
    dsimp only [Indexed.plain,active]
    rw [size];rfl
  have hit : (plain ⟨0,1⟩).element (active h i (k+1)) i k = some (v,active h i (k+1)) := by
    dsimp only [Indexed.plain,active]
    rw [Indexed.Literal.read_data atPair field];rfl
  exact .emit rfl len (by decide) small (.value hit)

def Destructured (h : Heap S) (i : ObjectId) (x y : Value) :=
  let u := (h.allocate cursor).2
  ∃ a b, Pull u i 0 x a ∧ Pull a i 1 y b ∧
    (∀ hooks, Closing.Closed hooks b h.nodes.length (.normal ()) (.normal (),b)) ∧
    ∀ j o, h.node j = some o → b.node j = some o

theorem bind (chain : Chain h) (atPair : h.node i = some (array id [x,y])) :
    Destructured h i x y := by
  let u := (h.allocate cursor).2
  have node : u.node i = some (array id [x,y]) := Heap.allocate_preserves atPair _
  have first : Pull u i 0 x (after u x) := pull node (by decide) rfl
  have last : Pull (after u x) i 1 y (after (after u x) y) :=
    pull (first.retained i _ node) (by decide) rfl
  have kept (j o) (hit : h.node j = some o) :=
    last.retained _ _ (first.retained _ _ (Heap.allocate_preserves hit cursor))
  have rest : Chain (after (after u x) y) :=
    ⟨kept _ _ chain.root,kept _ _ chain.parentNode,kept _ _ chain.protoNode⟩
  refine ⟨_,_,first,last,closed rest ?_ ?_,kept⟩
  · exact last.retained _ _ (first.retained _ _ (Heap.node_allocate h _))
  · have enough : 1 ≤ h.nodes.length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt atPair)
    dsimp only [after,u,Heap.allocate]
    rw [List.length_append,List.length_append,List.length_append]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ enough))

end JsProof.Objects.Intl.BindPair
