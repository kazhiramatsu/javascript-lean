import Test262ResourceEffectRealm

/-! Callbacks capture ordinary arrays. Reuse the array-edit transition for push and slice on a projection of the same nodes. Only this receiver and the fresh result can be arrays touched by the operation. Their prototypes are pristine and all elements are data properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

def makeArray (h : World) (xs : List V) : Option (V × World) := do
  let o ← Arrays.literal (some 31) (xs.map some)
  let (i,t) := h.allocate o
  return (.object i,t)

theorem array_fresh {h values v t} (ok : makeArray h values = some (v,t)) :
    ∃ i o, Arrays.literal (some 31) (values.map some) = some o ∧
      v = .object i ∧ h.node i = none ∧ t.node i = some o ∧
      t.extra = h.extra := by
  obtain ⟨o,lit,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨_,o,lit,rfl,h.allocate_fresh o,h.node_allocate o,rfl⟩

namespace Log
def project (h : World) (i : ObjectId) : SearchEffects.Realm :=
  ⟨h.nodes,{base := {arrays := [i]}}⟩

def allocate (h : SearchEffects.Realm) (_ : ObjectId) (n : Nat) :
    Option (Outcome SearchEffects.State ObjectId) := do
  guard (n ≤ Arrays.maxLength)
  let (_,t) := ArrayScripts.allocate (SearchEffects.project h) (Arrays.build (some 31) n [])
  return (.normal h.nodes.length,SearchEffects.merge h t)

def ops := { EditScripts.ops with allocate := allocate }

def run (env : Env) (h : World) (x : String) (push : Option V) : Option (V × World) := do
  let i ← ref env h x
  let o ← h.node i
  guard (o.prototype = some 31)
  let method := if push.isSome then "push" else "slice"
  let fn := if push.isSome then 36 else 37
  guard (load env.family h i method = some (.object fn))
  let op := if push.isSome then ArrayUpdate.Method.ends .push else .cut .slice
  let (.normal v,t) ← ArrayUpdate.invoke ops (project h i) ⟨op,.object i,push.toList⟩ 24 | none
  return (v,{h with nodes := t.nodes})

def request (i : ObjectId) (arg : Option V) : ArrayUpdate.Request :=
  ⟨if arg.isSome then .ends .push else .cut .slice,.object i,arg.toList⟩

theorem executed {env h x arg v u} (ok : run env h x arg = some (v,u)) :
    ∃ i t n, ref env h x = some i ∧
      Reads env.family h i (if arg.isSome then "push" else "slice") (.object (if arg.isSome then 36 else 37)) ∧
      ArrayUpdate.Executes ops (project h i) (request i arg) (.normal v,t) n ∧ n ≤ 24 ∧
      u.nodes = t.nodes ∧ u.extra = h.extra := by
  obtain ⟨i,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,access,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,t⟩,step,last⟩ := Assign.bind_some_iff.mp rest
  cases c <;> cases last
  obtain ⟨n,run,le⟩ := ArrayUpdate.invoke_iff.mp step
  exact ⟨i,t,n,found,load_iff.mp (gate.mp access),run,le,rfl,rfl⟩

def push (env : Env) (h : World) (x : String) (v : V) : Option World :=
  (run env h x (some v)).map Prod.snd

def dense : Nat → List V → Object → Bool
  | _,[],_ => true
  | n,x::xs,o =>
    decide (o.own (Assign.indexKey n) = some (.fresh x)) && dense (n+1) xs o

def element : List V → Nat → Option V
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => element xs n

theorem present {xs o i} (ok : dense i xs o = true) :
    ∀ n v, element xs n = some v → o.own (Assign.indexKey (i+n)) = some (.fresh v) := by
  induction xs generalizing i with
  | nil => intro n v bad; cases bad
  | cons x rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro n v hit
    cases n with
    | zero =>
      cases hit
      exact of_decide_eq_true head
    | succ n =>
      have eq := ih tail n v hit
      rw [Nat.add_assoc,Nat.add_comm 1 n] at eq
      exact eq

end Log

def data (h : World) (i : ObjectId) (k : Key) : Option V := do
  let some ⟨_,.data v _ _ _⟩ ← search h i k h.nodes.length | none
  return v

theorem accessed {h i k v} (ok : data h i k = some v) (f : Family) :
    Get (ResourceStack.calls f) h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨hit,got,last⟩ := Assign.bind_some_iff.mp ok
  cases hit with
  | none => cases last
  | some p =>
    obtain ⟨j,d⟩ := p
    cases d <;> cases last
    exact ⟨_,search_iff.mpr got,.data⟩

def readKeys (h : World) : V → List Key → Option V
  | v,[] => some v
  | .object i,k :: ks => do readKeys h (← data h i k) ks
  | _,_ => none

def source (env : Env) (h : World) : Source → Option V
  | .constant v => some v
  | .read x ks => do readKeys h (← lookup env h x) ks

end JsProof.Test262.ResourceEffect
