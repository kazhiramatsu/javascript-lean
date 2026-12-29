import Test262BufferWindowCell

/-!
Ordered checks and updates. A successful call and an expected throw are different steps. A detached buffer cannot be read through a stale view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

inductive Op where
  | method
  | alter (action : Mark)
  | write (value : Nat)
  | call (a z : Input) (want : Want)
  | compare (values : List Nat)
  | size (n : Nat)
  | log (events : List Mark)
  | custom (args : Slice.Arguments) (trace name : Text)

def overwrite (value : Nat) (m : Machine) : Option Machine := do
  let ⟨.array n _,false⟩ := m.source | none
  guard (0 < n ∧ value ≤ 255)
  let data ← write 0 0 value m.state.data
  return {m with state := {m.state with data}}

theorem overwritten {value m t} (ok : overwrite value m = some t) :
    t.source = m.source ∧ t.destination = m.destination ∧ Preserves m.state.data t.state.data := by
  rw [overwrite] at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := GeneratorMeta.unpack ok
    obtain ⟨_,store,ok⟩ := GeneratorMeta.unpack ok
    cases ok
    exact ⟨rfl,rfl,write_preserves store⟩
  all_goals cases ok

def altered (e : Mark) (m : Machine) : Option Machine := do
  let (b,s) ← action e m.source m.state
  return ⟨b,s,m.destination⟩

def step (m : Machine) : Op → Option Machine
  | .method =>
    if ((BufferBrand.prepare .slice).role BufferBrand.callee).callable then some m else none
  | .alter e => altered e m
  | .write v => overwrite v m
  | .call a z w => invoke m a z w
  | .compare ns =>
    if m.destination = some ns.length ∧ matchesBytes m.state.data 0 ns = true then some m else none
  | .size n =>
    if inspect (.byteLength false) (some m.source.slots) = .normal (sizeValue n)
      then some m else none
  | .log events => if m.state.log = events then some m else none
  | .custom args trace name =>
    if Custom.invoke m.source.slots.size args = some (trace,name) then some m else none

def Stepped (m : Machine) (op : Op) (t : Machine) : Prop :=
  match op with
  | .method =>
    BufferBrand.extract (BufferBrand.initial .slice) .slice =
      some (BufferBrand.callee,BufferBrand.prepare .slice) ∧
    ((BufferBrand.prepare .slice).role BufferBrand.callee).callable = true ∧ m = t
  | .alter e => action e m.source m.state = some (t.source,t.state) ∧ m.destination = t.destination
  | .write v => overwrite v m = some t
  | .call a z w => Invoked m a z w t
  | .compare ns =>
    (m.destination = some ns.length ∧ Viewed m.state.data 0 ns) ∧ m = t
  | .size n =>
    inspect (.byteLength false) (some m.source.slots) = .normal (sizeValue n) ∧ m = t
  | .log events => m.state.log = events ∧ m = t
  | .custom args trace name =>
    Custom.Rejected m.source.slots.size args trace name ∧ m = t

theorem decided (p : Prop) [Decidable p] :
    (if p then some m else none) = (some t : Option Machine) ↔ p ∧ m = t := by
  split
  next yes => exact ⟨fun h => ⟨yes,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  next no => exact ⟨fun h => (nomatch h),fun h => False.elim (no h.1)⟩

theorem step_iff : step m op = some t ↔ Stepped m op t := by
  cases op with
  | method =>
    obtain ⟨get,call,_⟩ := BufferBrand.extracted .slice
    rw [step,Stepped,decided]
    exact ⟨fun h => ⟨get,h⟩,fun h => h.2⟩
  | alter e =>
    rw [step,Stepped]
    constructor
    · intro ok
      obtain ⟨⟨b,s⟩,act,ok⟩ := GeneratorMeta.unpack ok
      cases ok
      exact ⟨act,rfl⟩
    · rintro ⟨ok,eq⟩
      apply GeneratorMeta.repack ok
      dsimp only
      rw [eq]
      rfl
  | write => exact Iff.rfl
  | call => exact invoke_iff
  | compare => rw [step,Stepped,decided,viewed_iff]
  | size => rw [step,Stepped,decided]
  | log => rw [step,Stepped,decided]
  | custom => rw [step,Stepped,decided,Custom.invoke_iff]

def execute (m : Machine) : List Op → Option Machine
  | [] => some m
  | op::os => (step m op).bind (fun u => execute u os)

inductive Steps : Machine → List Op → Machine → Prop where
  | done : Steps m [] m
  | more : Stepped m op t → Steps t os u → Steps m (op::os) u

theorem execute_iff : execute m os = some t ↔ Steps m os t := by
  induction os generalizing m with
  | nil => exact ⟨fun ok => by cases ok; exact .done,fun ok => by cases ok; rfl⟩
  | cons op os ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := GeneratorMeta.unpack ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact GeneratorMeta.repack (step_iff.mpr first) (ih.mpr rest)

end JsProof.Test262.BufferWindow
