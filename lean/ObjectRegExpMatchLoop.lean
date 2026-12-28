import ObjectRegExpMatchCollect
import ObjectPostTestBounded

/-! The collector stops only on an abrupt completion or an actual
null result from exec. The last requested match determines the heap.
The checker never maps an exhausted budget to a JavaScript result. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatches
open RegExpExec (Ops Request)
variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S}
  {array proto : ObjectId}

structure Cursor (S : Type) where
  heap : Heap S
  count : Nat

variable {x y : Cursor S}

abbrev Action := PostTest.Action (Completion Value)

def classify (array n : Nat) : Answer S → Action × Cursor S
  | (.normal none,t) =>
    (.exit (.normal (if n = 0 then .primitive .null else .object array)),⟨t,n⟩)
  | (.normal (some _),t) => (.again,⟨t,n+1⟩)
  | (.throwValue e,t) => (.exit (.throwValue e),⟨t,n⟩)
  | (.typeError,t) => (.exit .typeError,⟨t,n⟩)

def step (ops : Ops S) (q : Request) (array : Nat) (x : Cursor S) := do
  let ans ← next ops q array x.count x.heap
  return classify array x.count ans

def Step (ops : Ops S) (q : Request) (array : Nat) (x : Cursor S) (k : Action)
    (y : Cursor S) :=
  ∃ ans, Next ops q array x.count x.heap ans ∧ classify array x.count ans = (k,y)

theorem step_iff : step ops q array x = some (k,y) ↔ Step ops q array x k y := by
  constructor
  · intro hit
    obtain ⟨ans,got,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨ans,next_iff.mp got,Option.some.inj done⟩
  · rintro ⟨ans,got,eq⟩
    rw [step,next_iff.mpr got]
    exact congrArg some eq

theorem count (yes : Step ops q array x .again y) : y.count = x.count+1 := by
  obtain ⟨⟨k,t⟩,_,eq⟩ := yes
  cases k with
  | typeError | throwValue => cases eq
  | normal answer =>
    cases answer with
    | none => cases eq
    | some => cases eq;rfl

theorem exhausted (miss : RegExpExec.Executes ops h q.receiver q.subject (.normal none,t)) :
    Step ops q array ⟨h,n⟩ (.exit (.normal (if n = 0 then .primitive .null else .object array)))
      ⟨t,n⟩ :=
  ⟨_,.normal miss rfl,rfl⟩

theorem ran_iff : PostTest.run (step ops q array) fuel x = some (c,y) ↔
    PostTest.Within (Step ops q array) fuel x c y :=
  PostTest.within_iff step_iff

theorem complete : (∃ fuel, PostTest.run (step ops q array) fuel x = some (c,y)) ↔
    PostTest.Ran (Step ops q array) x c y := by
  constructor
  · rintro ⟨_,done⟩
    exact PostTest.erase (ran_iff.mp done)
  · intro ok
    obtain ⟨n,all⟩ := PostTest.finite ok
    exact ⟨n,ran_iff.mpr (all n (Nat.le_refl n))⟩

def collect (ops : Ops S) (q : Request) (proto fuel : Nat) (h : Heap S) :
    Option (Outcome S Value) := do
  let (a,t) := allocate proto h
  let (c,y) ← PostTest.run (step ops q a) fuel ⟨t,0⟩
  return (c,y.heap)

def Collected (ops : Ops S) (q : Request) (proto fuel : Nat) (h : Heap S)
    (out : Outcome S Value) :=
  let (a,t) := allocate proto h
  ∃ c y, PostTest.Within (Step ops q a) fuel ⟨t,0⟩ c y ∧ (c,y.heap) = out

theorem collect_iff :
    collect ops q proto fuel h = some out ↔ Collected ops q proto fuel h out := by
  unfold collect Collected
  cases u : allocate proto h
  constructor
  · intro hit
    obtain ⟨⟨c,y⟩,ran,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨c,y,ran_iff.mp ran,Option.some.inj done⟩
  · rintro ⟨c,y,ran,eq⟩
    dsimp only
    rw [ran_iff.mpr ran]
    exact congrArg some eq

theorem unique_collection (left : Collected ops q proto m h a)
    (right : Collected ops q proto n h b) : a = b := by
  unfold Collected at left right
  generalize allocate proto h = start at left right
  cases start
  obtain ⟨c,x,run1,rfl⟩ := left
  obtain ⟨d,y,run2,rfl⟩ := right
  obtain ⟨rfl,rfl⟩ := PostTest.unique (ran_iff.mpr run1) (ran_iff.mpr run2)
  rfl

end JsProof.Objects.RegExpMatches
