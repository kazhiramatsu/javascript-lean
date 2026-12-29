import ObjectPartialSet
import Test262JSONCallback
import Test262CompoundNumbers
import ObjectIntegrityOrdinary

/-! One accessor on a fresh ordinary object. Its closed body can
increment a captured Number counter or write a named property of the
captured object. Distinct receiver and function identities are checked.
No setter is installed. Unmodeled calls remain unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGetterOrder
open Objects
open Values (Text Number)
open GeneratorMeta (V ascii num)
open JSONDirect (Literal)
open JSONStringRealm (State Facts)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def count (s : State) : Option Number := do
  let .primitive (.number n) ← JSONStringRealm.localValue s "#count" | none
  return n

def save (s : State) (n : Number) : State :=
  {s with extra := {s.extra with locals := [("#count",.primitive (.number n))]}}

theorem saved (s : State) (n : Number) : count (save s n) = some n := rfl

def bump (s : State) : Option State := do
  let n ← count s
  let m ← Compound.ArithmeticNumber.sum n (Number.ofNat 1)
  return save s m

theorem bumped {s t} (ok : bump s = some t) :
    ∃ a b, count s = some a ∧ Compound.ArithmeticNumber.sum a (Number.ofNat 1) = some b ∧
      count t = some b ∧ t.nodes = s.nodes := by
  unfold bump at ok
  obtain ⟨a,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨b,added,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨a,b,first,added,saved s b,rfl⟩

def unsupported : PartialAccess.Calls? Facts := fun _ _ _ _ => none

def store (s : State) (i : ObjectId) (key : Text) (x : Literal) : Option State := do
  guard (key != ascii "__proto__")
  let d ← x.eval
  let (.normal true,t) ← PartialAccess.set unsupported s i (.string key) (.primitive d)
    (.object i) s.nodes.length | none
  return t

def Stored (s : State) (i : ObjectId) (key : Text) (x : Literal) (t : State) :=
  ∃ d, x.eval = some d ∧
    ∀ f, Objects.Set f s i (.string key) (.primitive d) (.object i) s.nodes.length (.normal true,t)

theorem stored {s i k x t} (ok : store s i k x = some t) : Stored s i k x t := by
  unfold store at ok
  obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
  obtain ⟨d,read,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨answer,t'⟩,ran,last⟩ := bind_some_iff.mp ok
  cases answer with
  | normal written =>
    cases written with
    | false => cases last
    | true =>
      cases last
      exact ⟨d,read,fun f => PartialAccess.set_iff.mp ran f⟩
  | _ => cases last

inductive Action where
  | increment
  | assign (key : Text) (v : Literal)
  deriving Repr, Lean.ToExpr

structure Handler where
  owner : ObjectId
  fn : ObjectId
  action : Action
  result : Literal

def change (s : State) (i : ObjectId) : Action → Option State
  | .increment => bump s
  | .assign k x => store s i k x

def calls (g : Handler) : PartialAccess.Calls? Facts := fun fn receiver args s => do
  guard (decide (fn = g.fn ∧ receiver = .object g.owner ∧ args = []))
  let t ← change s g.owner g.action
  let d ← g.result.eval
  return (.normal (.primitive d),t)

theorem called {g fn recv args s out} (ok : calls g fn recv args s = some out) :
    fn = g.fn ∧ recv = .object g.owner ∧ args = [] ∧
      ∃ t d, change s g.owner g.action = some t ∧ g.result.eval = some d ∧
        out = (.normal (.primitive d),t) := by
  unfold calls at ok
  obtain ⟨_,test,ok⟩ := bind_some_iff.mp ok
  obtain ⟨a,b,c⟩ := of_decide_eq_true (acceptedGuard test)
  obtain ⟨t,changed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨d,read,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨a,b,c,t,d,changed,read,rfl⟩

def read (g : Handler) (s : State) : V → Text → Option (Outcome Facts V)
  | .object i,key => do
    if JSONStringRealm.inherited key then
      let o ← s.node i
      guard ((o.own (.string key)).isSome)
    PartialAccess.get (calls g) s i (.string key) (.object i) s.nodes.length
  | other,key => JSONStringRealm.read s other key

theorem reads {g s i key out} (ok : read g s (.object i) key = some out) :
    PartialAccess.get (calls g) s i (.string key) (.object i) s.nodes.length = some out := by
  rw [read] at ok
  cases flag : JSONStringRealm.inherited key with
  | false => rw [flag] at ok; exact ok
  | true =>
    rw [flag] at ok
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
    obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
    exact done

theorem invoked {g s i key out owner fn setter e c}
    (found : Search s i (.string key) s.nodes.length
      (some ⟨owner,.accessor (some fn) setter e c⟩))
    (ok : read g s (.object i) key = some out) :
    calls g fn (.object i) [] s = some out :=
  (PartialAccess.getter found.run).mp (reads ok)

def ops (g : Handler) (start : State) : JSONSetup.Ops Facts :=
  { JSONStringRealm.ops start with writer :=
    { JSONStringRealm.writer start with getV := read g, call := fun _ _ _ _ => none } }

theorem all_extensions {g start s i key out}
    (ok : (ops g start).writer.getV s (.object i) key = some out) (f : Calls Facts) :
    Get (PartialAccess.complete (calls g) f) s i (.string key) (.object i) s.nodes.length out :=
  PartialAccess.get_iff.mp (reads ok) f

end JsProof.Test262.JSONGetterOrder
