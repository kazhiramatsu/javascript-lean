import FlowIntrinsicHeap
import Test262IntrinsicOwnObserve

/-!
Value references are actual [[Get]] operations with budget one.
For descriptor objects a function-valued "get" slot must contain the
original getter identity. Its callability comes from the initial realm,
without a decidability assumption on the callable predicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def refuse : Calls S := fun _ _ _ h => (.typeError,h)

def read (i : ObjectId) (k : Key) : Code S V :=
  .action (fun h => do
    let (.normal v,t) ← Objects.get refuse h i k (.object i) 1 | none
    return (v,t)) "expected a value without accessor execution"

theorem uniform {d : Option Descriptor}
    (op : Objects.Read refuse h (.object i) d (.normal v,t)) :
    h = t ∧ ∀ call, Objects.Read call h (.object i) d (.normal v,h) := by
  cases op with
  | absent => exact ⟨rfl,fun _ => .absent⟩
  | data => exact ⟨rfl,fun _ => .data⟩
  | missing => exact ⟨rfl,fun _ => .missing⟩

theorem read_iff : Runs sys (read i k) h v t ↔ Reads h i k v ∧ h = t := by
  rw [read,Runs.action_iff]
  constructor
  · intro ok
    cases hit : Objects.get refuse h i k (.object i) 1 with
    | none => rw [hit] at ok; cases ok
    | some pair =>
      rw [hit] at ok
      obtain ⟨out,u⟩ := pair
      cases out with
      | typeError | throwValue => cases ok
      | normal x =>
        obtain ⟨_,path,got⟩ := Objects.get_iff.mpr hit
        obtain ⟨rfl,all⟩ := uniform got
        cases ok
        exact ⟨fun call => ⟨_,path,all call⟩,rfl⟩
  · rintro ⟨got,rfl⟩
    rw [Objects.get_iff.mp (got refuse)]; rfl

def equal (i : ObjectId) (k : Key) (v : V) : Code S Unit :=
  (read i k).bind fun x => ensure (decide (x = v))

theorem equal_iff : Runs sys (equal i k v) h () t ↔ Reads h i k v ∧ h = t := by
  rw [equal,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,get,last⟩
    obtain ⟨seen,rfl⟩ := read_iff.mp get
    obtain ⟨eq,state⟩ := ensure_iff.mp last
    cases of_decide_eq_true eq
    exact ⟨seen,state⟩
  · rintro ⟨seen,eq⟩
    exact ⟨_,_,read_iff.mpr ⟨seen,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,eq⟩⟩

theorem read_object (seen : Reads h i k (.object j)) :
    ∃ w e c, HasSlot h i k (.data (.object j) w e c) := by
  obtain ⟨_,path,read⟩ := seen refuse
  cases path with
  | parent _ _ _ impossible => cases impossible
  | missing => cases read
  | own node slot =>
    cases read with
    | data => exact ⟨_,_,_,_,node,slot⟩

theorem getter_callable {g : ObjectId} (result : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) (seen : Reads h j Part.getter.key (.object g)) :
    callable g := by
  obtain ⟨_,_,_,_,obj,own⟩ := read_object seen
  cases Option.some.inj (result.symm.trans obj)
  rw [materialized] at own
  cases d with
  | data => cases own
  | accessor getter setter e c =>
    cases getter with
    | none => cases own
    | some id =>
      cases own
      exact valid _ setter e c rfl

theorem getter_unchanged {g : ObjectId} (result : h.node j = some (materialize proto d))
    (slot : contents d Part.getter = some (.object g)) :
    Trace (read j Part.getter.key) h (.object g) h :=
  trace_iff.mpr (read_iff.mpr ⟨member result slot,rfl⟩)

end JsProof.Test262.IntrinsicPlans
