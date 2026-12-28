import Test262RegExpAttributes

/-! The callback reads its next value, copies it into a local binding,
clears the outer cell and returns a fresh object with an own getter.
The hidden labels below cannot be JavaScript identifiers in this
grammar. There is a single live captured value and its getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpZero
open Objects
open Values (Text)
open StringScripts (State World proto)
open RegExpClosures (localVar write read_back frame Reply)
open RegExpIterator (functionPrototype)
open RegExpExec (zeroKey)

inductive Effect where
  | disable | poison
  deriving Lean.ToExpr

inductive Plan where
  | direct
  | once (effect : Effect) (item : Text)
  deriving Lean.ToExpr

def pending := "#next"
def captured := "#captured"
def reader := "#reader"
def poison := "#poison"

def text (s : Text) := Objects.Value.primitive (.text s)
def exhausted := Objects.Value.primitive .null

def attach (h : World) (k : Key) : ObjectId × World :=
  let (target,t) := h.allocate (proto 0)
  let (fn,u) := t.allocate (proto functionPrototype)
  let p := proto 0 [(k,.fresh (.object fn))]
  (target,write (u.setNode target p) poison (.object fn))

theorem attached (h : World) (k : Key) :
    let (obj,t) := attach h k
    ∃ fn, t.node obj = some (proto 0 [(k,.fresh (.object fn))]) ∧
      localVar t poison = some (.object fn) ∧ h.node obj = none ∧
      t.node fn = some (proto functionPrototype) ∧ obj ≠ fn := by
  let a := h.allocate (proto 0)
  let f := a.2.allocate (proto functionPrototype)
  let p := proto 0 [(k,.fresh (.object f.1))]
  have different : a.1 ≠ f.1 := by
    change h.nodes.length ≠ (h.nodes ++ [proto 0]).length
    rw [List.length_append]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have first : f.2.node a.1 = some (proto 0) := by
    exact Heap.allocate_preserves (h.node_allocate (proto 0)) _
  refine ⟨f.1,Heap.node_setNode first p,read_back _ _ _,h.allocate_fresh (proto 0),?_,different⟩
  change (f.2.setNode a.1 p).node f.1 = _
  rw [Heap.node_setNode_other _ (Ne.symm different)]
  exact a.2.node_allocate _

def direct (h : World) : Reply :=
  let (i,t) := h.allocate (proto 0)
  let (obj,u) := attach t Conversion.toStringKey
  let result := proto 0 [(zeroKey,.fresh (.object obj))]
  (.normal (.object i),u.setNode i result)

def issue (h : World) (v : Objects.Value) : Reply :=
  let c := write (write h captured v) pending exhausted
  let (i,t) := c.allocate (proto 0)
  let (fn,u) := t.allocate (proto functionPrototype)
  let o := proto 0 [(zeroKey,.accessor (some fn) none true true)]
  (.normal (.object i),write (u.setNode i o) reader (.object fn))

theorem issued (h : World) (v : Objects.Value) :
    ∃ i fn t, issue h v = (.normal (.object i),t) ∧ h.node i = none ∧
      t.node i = some (proto 0 [(zeroKey,.accessor (some fn) none true true)]) ∧
      localVar t reader = some (.object fn) := by
  let c := write (write h captured v) pending exhausted
  let a := c.allocate (proto 0)
  let f := a.2.allocate (proto functionPrototype)
  let o := proto 0 [(zeroKey,.accessor (some f.1) none true true)]
  have first : f.2.node a.1 = some (proto 0) :=
    Heap.allocate_preserves (c.node_allocate (proto 0)) _
  exact ⟨a.1,f.1,_,rfl,h.allocate_fresh (proto 0),Heap.node_setNode first o,read_back _ _ _⟩

def execute (plan : Plan) (h : World) : Option Reply :=
  match plan with
  | .direct => some (direct h)
  | .once .. => do
    let v ← localVar h pending
    if v = exhausted then return (.normal exhausted,h) else return issue h v

theorem stop (done : localVar h pending = some exhausted) (e : Effect) (s : Text) :
    execute (.once e s) h = some (.normal exhausted,h) := by
  rw [execute,done];rfl

theorem hit (first : localVar h pending = some v) (yes : v ≠ exhausted)
    (e : Effect) (s : Text) : execute (.once e s) h = some (issue h v) := by
  rw [execute,first]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_right yes]
  rfl

theorem cells (h : World) (v : Objects.Value) :
    localVar (issue h v).2 pending = some exhausted ∧
    localVar (issue h v).2 captured = some v := by
  let t := write (write h captured v) pending exhausted
  let a := t.allocate (proto 0)
  let f := a.2.allocate (proto functionPrototype)
  let o := proto 0 [(zeroKey,.accessor (some f.1) none true true)]
  let u := f.2.setNode a.1 o
  change localVar (write u reader (.object f.1)) pending = _ ∧
    localVar (write u reader (.object f.1)) captured = _
  rw [frame _ _ _ _ (show reader ≠ pending by decide),
    frame _ _ _ _ (show reader ≠ captured by decide)]
  change localVar t pending = _ ∧ localVar t captured = _
  exact ⟨read_back _ _ _,(frame _ _ _ _ (show pending ≠ captured by decide)).trans (read_back _ _ _)⟩

theorem after_issue (h : World) (e : Effect) (s : Text) (v : Objects.Value) :
    execute (.once e s) (issue h v).2 = some (.normal exhausted,(issue h v).2) :=
  stop (cells h v).1 _ _

end JsProof.Test262.RegExpZero
