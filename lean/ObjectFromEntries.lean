import ObjectFromEntriesWrite
import ObjectKeyedConstructorLaws

/-! The object-input branch of Object.fromEntries. A fresh ordinary
object and private adder precede GetIterator. The paired-entry
AddEntriesFromIterable loop starts at acquire, with no public lookup
of an adder. The adder's identity cannot be inspected by user code.
Its private node records identity only. Iterator operations use the
same abstract calls and heap as key conversion and IteratorClose. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FromEntries
open Assignment.Closing (Hooks)
open Keyed.Constructor (End Context Frame Runs)

structure Policy (S : Type) where
  calls : Hooks S
  prototype : ObjectId
  iterator : SymbolId
  propertyKey : Heap S → Value → Outcome S Key

variable {S : Type} (p : Policy S)

def add (self : ObjectId) (h : Heap S) (raw v : Value) : Outcome S Value :=
  match p.propertyKey h raw with
  | (.normal k,t) => create t self k v
  | (.typeError,t) => (.typeError,t)
  | (.throwValue err,t) => (.throwValue err,t)

def invoke (self : ObjectId) (h : Heap S) : List Value → Outcome S Value
  | [k,v] => add p self h k v
  | _ => (.typeError,h)

def dispatch (self adder : ObjectId) : Hooks S where
  callable h fn := decide (fn = adder) || p.calls.callable h fn
  call fn receiver args h :=
    if fn = adder then invoke p self h args
    else p.calls.call fn receiver args h

def target (i : ObjectId) : Object := {prototype := some i}

def initialized (h : Heap S) : Heap S :=
  ((h.allocate (target p.prototype)).2.allocate {}).2

def context (h : Heap S) : Context := ⟨h.nodes.length,.map,p.iterator⟩

def hooks (h : Heap S) := dispatch p h.nodes.length (h.nodes.length+1)

def start (h : Heap S) (src : ObjectId) : Frame := .acquire src (h.nodes.length+1)

def run (fuel : Nat) (h : Heap S) (src : ObjectId) :=
  Keyed.Constructor.run (context p h) (hooks p h) fuel (initialized p h) (start h src)

def Applied (h : Heap S) (src : ObjectId) (out : End S) :=
  Runs (context p h) (hooks p h) (initialized p h) (start h src) out

theorem new_ids (h : Heap S) :
    h.node h.nodes.length = none ∧
    (initialized p h).node h.nodes.length = some (target p.prototype) ∧
    (initialized p h).node (h.nodes.length+1) = some {} ∧
    ∀ i old, h.node i = some old → (initialized p h).node i = some old := by
  refine ⟨h.allocate_fresh {},Heap.allocate_preserves (h.node_allocate _) _,?_,
    fun _ _ prior => Heap.allocate_preserves (Heap.allocate_preserves prior _) _⟩
  let a := (h.allocate (target p.prototype)).2
  have size : a.nodes.length = h.nodes.length+1 := by
    simp only [a,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rw [← size]
  exact a.node_allocate _

variable {p} {h : Heap S} {src : ObjectId} {out : End S}

theorem sound (ok : run p n h src = some out) : Applied p h src out :=
  Keyed.Constructor.run_sound ok

theorem Applied.complete (ok : Applied p h src out) :
    ∃ bound, ∀ fuel ≥ bound, run p fuel h src = some out :=
  Keyed.Constructor.Runs.complete ok

theorem run_iff : (∃ n, run p n h src = some out) ↔ Applied p h src out := by
  constructor
  · rintro ⟨n,success⟩; exact sound success
  · intro witness
    obtain ⟨n,all⟩ := witness.complete
    exact ⟨n,all n (Nat.le_refl _)⟩

theorem Applied.unique (a : Applied p h src out) (b : Applied p h src other) :
    out = other := Keyed.Constructor.Runs.unique a b

end JsProof.Objects.FromEntries
