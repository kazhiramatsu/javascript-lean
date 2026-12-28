import Test262KeyedExtrasCapture
import Test262HeritageNative

/-!
ECMA-262 2026 CreateDynamicFunction and Function.prototype.bind.
A fixed current Realm supplies a host check. The only constructible
source has empty parameters and body, with direct = false. A bound
target returns a literal and ignores both this and all arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedExtras
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Insert (Owner)
open KeyedTable (Brand Leaf Base Reply)
open ObjectBox (World)

open KeyedRequest (State Cmd)
open Keyed (Entry)

abbrev Host := List Text → Text → Bool → Bool

def emptyOnly : Host := fun params body direct =>
  params.isEmpty && body.isEmpty && !direct

def constant (d : Datum) := KeyedRequest.Body.plain none (.emit d)

def make (host : Host) (s : State) : Creation → Option (V × State)
  | .generated => do
    guard (host [] [] false)
    let some (.ok .emptyFunction) := Heritage.describe .function .absent | none
    return KeyedRequest.allocate s (constant .undef)
  | .bound x d => do
    let (_,t) := KeyedRequest.allocate s (constant d)
    let _ ← ObjectBox.lookup t.data.heap x
    return KeyedRequest.allocate t (constant d)

def Created (host : Host) (s : State) (c : Creation) (fn : V) (t : State) : Prop :=
  match c with
  | .generated => host [] [] false = true ∧
    Heritage.describe .function .absent = some (.ok .emptyFunction) ∧
    KeyedRequest.allocate s (constant .undef) = (fn,t)
  | .bound x d =>
    let first := KeyedRequest.allocate s (constant d)
    ∃ self, ObjectBox.lookup first.2.data.heap x = some self ∧
      KeyedRequest.allocate first.2 (constant d) = (fn,t) ∧
      ∀ z caller args, KeyedRequest.body z caller args (constant d) =
        KeyedRequest.body z self ([] ++ args) (constant d)

variable {host : Host} {s t z : State} {c : Creation} {v : V}

theorem denied (deny : host [] [] false = false) : make host s .generated = none := by
  rw [make,deny];rfl

theorem make_iff : make host s c = some (v,t) ↔ Created host s c v t := by
  cases c <;> constructor
  · intro ok
    obtain ⟨_,permitted,done⟩ := unpack ok
    exact ⟨guarded permitted,rfl,Option.some.inj done⟩
  · rintro ⟨permitted,_,built⟩
    rw [make,permitted]
    exact congrArg some built
  · intro ok
    obtain ⟨_,self,done⟩ := unpack ok
    exact ⟨_,self,Option.some.inj done,fun _ _ _ => rfl⟩
  · rintro ⟨_,self,built,_⟩
    exact repack self (congrArg some built)

theorem bound_two_objects (s : State) (d : Datum) :
    let first := KeyedRequest.allocate s (constant d)
    let wrapper := KeyedRequest.allocate first.2 (constant d)
    first.1 ≠ wrapper.1 := by
  change Value.object s.data.heap.nodes.length ≠ Value.object (s.data.heap.nodes ++ [_]).length
  rw [List.length_append,List.length_singleton]
  exact fun eq => Nat.ne_of_lt (Nat.lt_succ_self _) (Value.object.inj eq)

theorem created_with {other : Host} (a : Created host s c v t)
    (allow : other [] [] false = true) : Created other s c v t := by
  cases c with
  | generated => exact ⟨allow,a.2⟩
  | bound => exact a

def invoke (host : Host) (s : State) (p : Site) : Option State := do
  let id ← KeyedTable.bound s.data p.owner
  let site ← KeyedInsert.select s.data id .computed
  let (k,u) ← KeyedRequest.leaf s p.keyExpr
  let (fn,t) ← make host u p.callback
  let q : Keyed.Insert.Request := ⟨site.owner,.computed,.object id,k,fn⟩
  let out ← Keyed.Insert.run KeyedRequest.methods t q
  guard (decide (out.result = .normal (.primitive p.expected)))
  return out.store

def Invoked (host : Host) (s : State) (p : Site) (z : State) : Prop :=
  ∃ id site k u fn t out, ObjectBox.lookup s.data.heap p.owner = some (.object id) ∧
    KeyedInsert.Selected s.data id .computed site ∧
    KeyedRequest.leaf s p.keyExpr = some (k,u) ∧ Created host u p.callback fn t ∧
    Keyed.Insert.Executes KeyedRequest.methods t ⟨site.owner,.computed,.object id,k,fn⟩ out ∧
    KeyedRequest.Events t ⟨site.owner,.computed,.object id,k,fn⟩ out ∧
    out.result = .normal (.primitive p.expected) ∧ z = out.store

theorem invoke_sound {p : Site} (ok : invoke host s p = some z) : Invoked host s p z := by
  obtain ⟨_,owner,more⟩ := unpack ok
  obtain ⟨_,found,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,k,more⟩ := unpack more
  obtain ⟨⟨_,_⟩,built,more⟩ := unpack more
  obtain ⟨_,ran,more⟩ := unpack more
  obtain ⟨_,eq,done⟩ := unpack more
  cases done
  have action := Keyed.Insert.run_iff.mp ran
  exact ⟨_,_,_,_,_,_,_,KeyedTable.bound_iff.mp owner,KeyedInsert.select_iff.mp found,k,
    make_iff.mp built,action,KeyedRequest.events action,of_decide_eq_true (guarded eq),rfl⟩
end JsProof.Test262.KeyedExtras
