import Test262PrivateGeneratorArray
import Test262ClassGeneratorLaws

/-!
A fresh dense literal is never modified or exposed to the caller. Its
pristine value iterator therefore visits the original elements in order.
Specialize yield* to these entries and simulate all next-only request
counts through the existing suspended generator machine.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

def segment (x : Datum) : Body := {result := .value (.literal x)}

def activation (owner receiver : ObjectId) (items : List Datum) : Activation :=
  ⟨owner,receiver,.undef,⟨items.map segment,{}⟩⟩

def current : List Datum → Generators.Result
  | [] => ⟨.undef,true⟩
  | x :: _ => ⟨x,false⟩

def Waiting (h : Store) (it owner receiver : ObjectId) (items : List Datum) : Prop :=
  Generators.Awaiting h it (activation owner receiver items) ∨
    (items = [] ∧ Generators.status h it = some .completed)

def FrameKept (h t : Store) : Prop :=
  t.nodes = h.nodes ∧ t.extra.slots = h.extra.slots ∧
    t.extra.locals = h.extra.locals ∧ t.extra.classes = h.extra.classes

theorem FrameKept.refl (h : Store) : FrameKept h h := ⟨rfl,rfl,rfl,rfl⟩

theorem FrameKept.trans {a b c} (first : FrameKept a b) (second : FrameKept b c) :
    FrameKept a c :=
  ⟨second.1.trans first.1,second.2.1.trans first.2.1,
    second.2.2.1.trans first.2.2.1,second.2.2.2.trans first.2.2.2⟩

theorem FrameKept.dense {h t arr items} (same : FrameKept h t) (before : Dense h arr items) :
    Dense t arr items := by
  refine before.frame (fun i o hit => ?_)
  rw [Heap.node,same.1]
  exact hit

/-- Each next step yields one value or returns the end marker.
    After the last item, one additional request completes the iterator. -/
theorem one_next {h it owner receiver items} (pending : Waiting h it owner receiver items) :
    ∃ after, Generators.next (applyCode 1) h it = some (.normal (current items),after) ∧
      Waiting after it owner receiver items.tail ∧ FrameKept h after ∧
      (if items.isEmpty then Generators.status after it = some .completed
       else Generators.status after it =
         some (.suspendedYield (activation owner receiver items.tail))) := by
  rcases pending with active | ⟨rfl,closed⟩
  · rw [Generators.run_awaiting _ active]
    let running := Generators.transition h it .executing
    cases items with
    | nil =>
      let stop := Generators.transition running it .completed
      exact ⟨stop,rfl,.inr ⟨rfl,Generators.status_transition _ _ _⟩,⟨rfl,rfl,rfl,rfl⟩,
        Generators.status_transition _ _ _⟩
    | cons x tail =>
      let later := activation owner receiver tail
      let pause := Generators.transition running it (.suspendedYield later)
      exact ⟨pause,rfl,.inl (.inr (Generators.status_transition _ _ _)),⟨rfl,rfl,rfl,rfl⟩,
        Generators.status_transition _ _ _⟩
  · rw [Generators.next,closed]
    exact ⟨h,rfl,.inr ⟨rfl,closed⟩,.refl _,closed⟩

def expected (items : List Datum) : Nat → List Generators.Result
  | 0 => []
  | n+1 => current items :: expected items.tail n

def repeatNext (h : Store) (it : ObjectId) : Nat → Option (List Generators.Result × Store)
  | 0 => some ([],h)
  | n+1 => do
    let (.normal result,next) ← Generators.next (applyCode 1) h it | none
    let (more,after) ← repeatNext next it n
    return (result :: more,after)

theorem all_next {h it owner receiver items} (pending : Waiting h it owner receiver items)
    (n : Nat) :
    ∃ final, repeatNext h it n = some (expected items n,final) ∧ FrameKept h final := by
  induction n generalizing h items with
  | zero => exact ⟨h,rfl,.refl _⟩
  | succ n ih =>
    obtain ⟨next,first,rest,frame,_⟩ := one_next pending
    obtain ⟨final,tail,last⟩ := ih rest
    refine ⟨final,?_,frame.trans last⟩
    rw [repeatNext,first]
    change (do let (more,after) ← repeatNext next it n
               return (current items :: more,after)) = some (expected items (n+1),final)
    rw [tail]
    rfl

theorem position (items : List Datum) (i : Nat) :
    nth (expected items (i+1)) i =
      some (match nth items i with | none => ⟨.undef,true⟩ | some x => ⟨x,false⟩) := by
  induction i generalizing items with
  | zero => cases items <;> rfl
  | succ i ih =>
    cases items with
    | nil => exact ih []
    | cons x xs => exact ih xs

theorem Dense.observation {h arr items i x} (dense : Dense h arr items)
    (atIndex : nth items i = some x) (call : Calls Memory) :
    nth (expected items (i+1)) i = some ⟨x,false⟩ ∧
    Get call h arr (Assign.indexKey i) (.object arr) 1 (.normal (.primitive x),h) := by
  rw [position,atIndex]
  exact ⟨rfl,dense.read atIndex call 0⟩

def start (h : Store) (owner receiver : ObjectId) (items : List Datum) :=
  Generators.allocate h (activation owner receiver items)

theorem started (h : Store) (owner receiver : ObjectId) (items : List Datum) :
    let (it,next) := start h owner receiver items
    h.node it = none ∧ Generators.status next it =
      some (.suspendedStart (activation owner receiver items)) ∧
    Waiting next it owner receiver items ∧
    (∀ i o, h.node i = some o → next.node i = some o) ∧
    (∀ a, findSlot next a = findSlot h a) := by
  obtain ⟨fresh,initial,_,same⟩ :=
    Generators.suspended_start h (activation owner receiver items)
  exact ⟨fresh,initial,.inl (.inl initial),fun _ _ hit => Heap.allocate_preserves hit {},same⟩
end JsProof.Test262.Classes.PrivateGenerator
