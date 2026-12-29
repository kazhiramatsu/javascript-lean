import Test262ArrayHighSetup
import ObjectArraySparseLimit
import ObjectProxyHas
import ObjectDelete
import ObjectArrayFromWrites

/-!
Non-index keys on the target array retain ordinary data descriptors.
The live get trap overrides length and delegates Reflect.get with the
original receiver. The missing has method takes the forwarding path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHigh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open ArrayReserve (Size)
set_option exponentiation.threshold 4096
open ArrayReserve (Memory Locals src target ctor proto handler trap numeric)
open Iteration

def links : Proxies.Hooks Locals :=
  { ArrayReserve.links with
    read := fun h f self i k r =>
      if f = trap ∧ self = handler ∧ i = target ∧ r = .object src then
        if k = lengthKey then (.normal (numeric h.extra.captured),h)
        else (Objects.get ArrayReserve.invoke h i k r h.nodes.length).getD (.typeError,h)
      else (.typeError,h) }

def lookup (h : Memory) (i : Nat) (k : Key) :=
  Proxies.get links ArrayReserve.invoke h i k (.object i)

def tests : Proxies.Presence.Hooks Locals where
  link := links.link
  method := fun h id => do
    let (.normal (.primitive .undef),t) ← Objects.get ArrayReserve.invoke h id (key "has")
      (.object id) h.nodes.length | none
    return (.normal none,t)
  call := fun _ _ _ _ => none

def has := Proxies.Presence.run tests

def species := {ArrayReserve.species with get := lookup}

def base := {ArrayReserve.ops with get := lookup, has := has}

def enforce (out : Outcome Locals Bool) :=
  Outcome.map (fun _ => ()) (Deletion.enforce true out)

def put (h : Memory) (i : Nat) (k : Key) (v : V) : Option (Outcome Locals Unit) := do
  if i = src then
    guard (decide (h.extra.form = .data))
    return ← (Objects.set ArrayReserve.invoke h i k v (.object i) h.nodes.length).map enforce
  guard (decide (i ≥ 13 ∧ k = lengthKey))
  let .primitive (.number x) := v | none
  ArrayFrom.arrayLength h i (← Arrays.asLength x)

def erase (h : Memory) (i : Nat) (k : Key) : Option (Outcome Locals Unit) := do
  guard (decide (i = src ∧ h.extra.form = .data))
  (Deletion.remove h i k).map enforce

def edit : ArrayEdit.Ops Locals where
  base := base
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine
  put := put
  erase := erase

def copy := {ArrayReserve.copies with edit := edit}

def Operation.run (h : Memory) (vs : List V) : Operation → Option (Outcome Locals V)
  | .update m => ArrayUpdate.invoke edit h ⟨m,.object src,vs⟩ 32
  | .copied => ArrayRange.invoke copy h ⟨.toSpliced,.object src,vs⟩ 32

def Operation.Executed (h : Memory) (vs : List V) (out : Outcome Locals V) : Operation → Prop
  | .update m => ∃ n, ArrayUpdate.Executes edit h ⟨m,.object src,vs⟩ out n ∧ n ≤ 32
  | .copied => ∃ n, ArrayRange.Executes copy h ⟨.toSpliced,.object src,vs⟩ out n ∧ n ≤ 32

theorem Operation.run_iff {op : Operation} {h : Memory} {vs : List V} {out : Outcome Locals V} :
    op.run h vs = some out ↔ op.Executed h vs out := by
  cases op with
  | update => exact ArrayUpdate.invoke_iff
  | copied => exact ArrayRange.invoke_iff

theorem Operation.again {op : Operation} {h : Memory} {vs : List V} {out other : Outcome Locals V}
    (a : op.Executed h vs out) (b : op.Executed h vs other) : out = other :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem deleted {h t : Memory} {i : Nat} {k : Key} (ok : erase h i k = some (.normal (),t)) :
    Deletion.Removed h i k (.normal true,t) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,gone,e⟩ := Assign.map_some rest
  cases status with
  | normal b => cases b <;> cases e; exact Deletion.remove_iff.mp gone
  | _ => cases e

theorem assigned {h t : Memory} {k : Key} {v : V}
    (ok : put h src k v = some (.normal (),t)) : Written h src k v t := by
  unfold put at ok
  rw [ite_eq_left (Eq.refl src)] at ok
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨status,u⟩,done,e⟩ := Assign.map_some rest
  cases status with
  | normal b => cases b <;> cases e; exact set_iff.mpr done
  | _ => cases e
end JsProof.Test262.ArrayHigh
