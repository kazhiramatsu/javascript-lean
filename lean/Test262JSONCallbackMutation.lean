import Test262JSONCallbackStore
import Test262JSONForwardWrite

/-! An edit evaluates the object reference before the right side. The
subset admits ordinary writable data stores, array named properties
and single argument push. Internal prototypes remain pristine. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCallback
open Objects
open GeneratorMeta (V ascii)
open JSONMethodState (State asPlain)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Mutation where
  | assign (key : Key)
  | push
  deriving Repr, Lean.ToExpr

def writableKey (w : World) (i : ObjectId) (k : Key) : Bool :=
  !JSONStringRealm.callable (asPlain w.heap) i &&
  (JSONStringRealm.wrapped (asPlain w.heap) i).isNone &&
  k != .string (ascii "__proto__") &&
  (w.heap.node i).any fun o =>
    o.prototype == some 0 ||
    (o.prototype == some 1 && k != .string (ascii "length") && k.arrayIndex.isNone)

def store (w : World) (i : ObjectId) (v : V) : Mutation → Option World
  | .assign key => do
    guard (writableKey w i key)
    let (.normal true,h) ← Objects.set (calls w.table) w.heap i key v (.object i)
      w.heap.nodes.length | none
    return {w with heap := h}
  | .push => do
    let h ← JSONForwardWrite.push w.heap i v
    return {w with heap := h}

inductive Changed (w : World) (i : ObjectId) (v : V) : Mutation → World → Prop where
  | assign : writableKey w i key = true →
      Objects.Set (calls w.table) w.heap i key v (.object i) w.heap.nodes.length
        (.normal true,h) →
      Changed w i v (.assign key) {w with heap := h}
  | push : JSONForwardWrite.Pushed w.heap i v h → Changed w i v .push {w with heap := h}

theorem changed {w i v op t} (ok : store w i v op = some t) : Changed w i v op t := by
  cases op with
  | push =>
    rw [store] at ok
    obtain ⟨h,saved,last⟩ := bind_some_iff.mp ok
    cases last
    exact .push (JSONForwardWrite.pushed saved)
  | assign key =>
    rw [store] at ok
    obtain ⟨_,keyOk,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨answer,h⟩,saved,last⟩ := bind_some_iff.mp ok
    cases answer with
    | normal success =>
      cases success with
      | false => cases last
      | true =>
        cases last
        exact .assign (acceptedGuard keyOk) (Objects.set_iff.mpr saved)
    | _ => cases last

def update (w : World) (name : String) (op : Mutation) (expr : Expr) : Option World := do
  let .object i ← localValue w name | none
  let (v,t) ← evaluate w expr
  store t i v op

def Edited (w : World) (name : String) (op : Mutation) (expr : Expr) (t : World) :=
  ∃ i v u, localValue w name = some (.object i) ∧ evaluate w expr = some (v,u) ∧
    Changed u i v op t

theorem edited {w name op expr t} (ok : update w name op expr = some t) :
    Edited w name op expr t := by
  unfold update at ok
  obtain ⟨base,got,ok⟩ := bind_some_iff.mp ok
  cases base with
  | object i =>
    obtain ⟨⟨v,u⟩,value,last⟩ := bind_some_iff.mp ok
    exact ⟨i,v,u,got,value,changed last⟩
  | _ => cases ok

def declare (w : World) (name : String) (expr : Expr) : Option World := do
  guard (localValue w name).isNone
  let (v,t) ← evaluate w expr
  return bindName t name v

def Declaration (w : World) (name : String) (expr : Expr) (t : World) :=
  localValue w name = none ∧
  ∃ v u, evaluate w expr = some (v,u) ∧ t = bindName u name v

theorem declared {w name expr t} (ok : declare w name expr = some t) :
    Declaration w name expr t := by
  unfold declare at ok
  obtain ⟨_,free,ok⟩ := bind_some_iff.mp ok
  obtain ⟨⟨v,u⟩,read,last⟩ := bind_some_iff.mp ok
  refine ⟨?_,v,u,read,(Option.some.inj last).symm⟩
  have clear := acceptedGuard free
  cases found : localValue w name with
  | none => rfl
  | some v => rw [found] at clear; cases clear

end JsProof.Test262.JSONCallback
