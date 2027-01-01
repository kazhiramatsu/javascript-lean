import FlowTemporalFieldsRead

/-!
Allocating the bag exposes the exact pre-allocation heap and fresh
identity. Successful field traversal visits every requested key.
A branded Temporal allocation carries its unique payload and preserves
previous objects, including the bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFields
open Objects Objects.Temporal TemporalWorld
open TemporalTypes (Part Bag Access Stage Result Atom Seen convert converted)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t : World S} {i : ObjectId}
  {xs : Bag} {ks more : List Part} {k : Part} {a : Option Atom} {stage : Stage}

def build (r : TemporalInvalid.Realm) (xs : Bag) : Code S ObjectId :=
  .read fun w =>
    .write (w.push (TemporalTypes.build r xs) none) (.done w.heap.nodes.length)

theorem build_iff {r : TemporalInvalid.Realm} :
    Runs sys (build r xs) w i t ↔ TemporalTypes.Made r w xs i t := by
  rw [build,Runs.read_iff,Runs.write_iff,Runs.done_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨(World.push_state w (TemporalTypes.build r xs) none).1,rfl,rfl⟩
  · exact fun ⟨_,eq,state⟩ => ⟨eq.symm,state.symm⟩

theorem retained {r : TemporalInvalid.Realm} (h : TemporalTypes.Made r w xs i t) :
    w.extendsHeap t ∧ TemporalTypes.Stored r xs i t := by
  obtain ⟨_,rfl,rfl⟩ := h
  obtain ⟨_,ok,slot,e⟩ := World.push_state w (TemporalTypes.build r xs) none
  exact ⟨e,ok,slot⟩

theorem visited (access : Access w i xs ks .proceed) (hit : k ∈ ks) :
    Seen w i k (TemporalTypes.lookup k xs) := by
  induction ks with
  | nil => cases hit
  | cons a ks ih =>
    cases access with
    | more seen _ tail =>
      cases hit with
      | head => exact seen
      | tail _ after => exact ih tail after

def unbranded (i : ObjectId) : Code S Unit :=
  .read fun w => ensure (w.internal i).isNone

theorem unbranded_iff : Runs sys (unbranded i) w () t ↔ w.internal i = none ∧ w = t := by
  rw [unbranded,Runs.read_iff,ensure_iff,Option.isNone_iff_eq_none]

def create (proto : Family → ObjectId) (v : Payload) : Code S ObjectId :=
  .action (fun w => w.create proto v) "invalid Temporal payload"

theorem create_iff {proto : Family → ObjectId} {v : Payload} :
    Runs sys (create proto v) w i t ↔ World.create w proto v = some (i,t) ∧
      World.Created w proto v i t := by
  rw [create,Runs.action_iff]
  constructor
  · intro hit
    have ok : v.valid = true := by
      rw [World.create] at hit
      split at hit
      · assumption
      · cases hit
    obtain ⟨j,u,alloc,correct⟩ := World.created w proto ok
    rw [hit] at alloc
    cases alloc
    exact ⟨hit,correct⟩
  · exact And.left

def proceed (i : ObjectId) (xs : Bag) (ks : List Part) : Code S Unit :=
  (inspect i xs ks).bind fun
    | .range => .blocked "Temporal range error during construction"
    | .proceed => .done ()

theorem proceed_iff : Runs sys (proceed i xs ks) w () t ↔
    Access w i xs ks .proceed ∧ w = t := by
  rw [proceed,Runs.bind_iff]
  constructor
  · rintro ⟨out,_,checked,ok⟩
    cases out <;> cases ok
    exact inspect_iff.mp checked
  · exact fun h => ⟨.proceed,_,inspect_iff.mpr h,.done⟩

end JsProof.Test262.TemporalFields
