import Test262ForOfResizeWitness

/-!
At most one transfer, occurring after a successful append. The
ready relation includes byte contents in addition to the current
extent. Any subsequent iterator attempt uses this updated block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

def Effect (p : Scenario) (e : Element) (s : State) (b k : Block) : Prop :=
  if due p s then Objects.Resizable.Resize 0 b (p.after e) true (true,k)
  else k = b

structure Ready (e : Element) (little : Bool) (s : State) (b : Block) : Prop where
  size : b.size = s.bytes
  capacity : b.maximum = 20*e.bytes
  before : s.changed = false → b.size = 10*e.bytes
  image : Image e little b

variable {p : Scenario} {e : Element} {s t : State} {n x : Nat}
  {b k : Block} {little : Bool}

theorem only_once (p : Scenario) (s : State) (done : s.changed = true) :
    due p s = false := by rw [due,done]; rfl

theorem transfer (ready : Ready e little s b) (allowed : p.after e ≤ 20*e.bytes) (x : Nat) :
    ∃ k, Effect p e s b k ∧ Ready e little (s.next p e x) k := by
  cases hit : due p s with
  | false =>
    refine ⟨b,?_,?_,ready.capacity,?_,ready.image⟩
    · rw [Effect,hit]; rfl
    · rw [State.next,hit]; exact ready.size
    · intro ok
      rw [State.next,hit] at ok
      exact ready.before (by simpa only [Bool.or_false] using ok)
  | true =>
    let out := Objects.Resizable.resized 0 b (p.after e)
    have small : p.after e ≤ b.maximum := by rw [ready.capacity]; exact allowed
    have resized : Objects.Resizable.Resize 0 b (p.after e) true (true,out) :=
      .transferred small
    have old : b.size = 10*e.bytes := by
      apply ready.before
      cases seen : s.changed with
      | false => rfl
      | true => rw [only_once p s seen] at hit; cases hit
    refine ⟨out,?_,?_,ready.capacity,?_,stored_after ready.image old resized⟩
    · rw [Effect,hit]; exact resized
    · rw [State.next,hit]; rfl
    · intro ok
      rw [State.next,hit] at ok
      cases status : s.changed <;> rw [status] at ok <;> cases ok

theorem read (ready : Ready e little s b) (view : s.bound p e = some n)
    (lt : s.index < n) :
    (p.offset+s.index+1)*e.bytes ≤ b.size ∧
    load e little (p.offset+s.index) b = .primitive (scalar e (s.current p)) ∧
    observed (load e little (p.offset+s.index) b) = some (.ofNat (s.current p)) := by
  have fits : (p.offset+s.index+1)*e.bytes ≤ b.size :=
    Nat.le_trans (room view lt) (Nat.le_of_eq ready.size.symm)
  have current := ready.image _ fits
  exact ⟨fits,current,(congrArg observed current).trans (number_of_scalar ..)⟩

theorem no_request (p : Scenario) (s : State) (none : p.request = .none) :
    due p s = false := by rw [due,none]; exact Bool.and_false _

theorem no_effect (ok : Effect p e s b k) (none : p.request = .none) :
    k = b := by
  rw [Effect,no_request _ _ none] at ok
  exact ok

end JsProof.Test262.ForOf.Resize
