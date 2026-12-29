import ObjectArrayDescriptor
import ObjectProxyDispatch

/-!
ECMA-262 (2025) 10.1.9.2, 10.4.2.1, 10.5.5, 10.5.6 and 10.5.9.
Data-only writes to an Array, possibly through a transparent Proxy
whose handler lookups mutate the heap. The original receiver survives
the Set fallback. Array DefineOwnProperty is used for both creates
and updates. Non-numeric length conversion and unsuccessful writes
are outside the successful fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.Forward
open Assign Properties
variable {S : Type}

def fresh (v : Value) : Fields :=
  {value := some v, writable := some true, enumerable := some true, configurable := some true}

def only (v : Value) : Fields := {value := some v}

def size (o : Object) (old : Nat) (w : Bool) (d : Fields) : Option Object :=
  match d.value with
  | some (.primitive (.number x)) =>
    (fromNumber o old w d x).bind fun result => if result.1 then some result.2 else none
  | _ => none

def apply (o : Object) (k : Key) (d : Fields) : Option Object :=
  (lengthOf o).bind fun pair =>
    if k = lengthKey then size o pair.1 pair.2 d else element o pair.1 pair.2 k d

abbrev Brand (S : Type) := Heap S → ObjectId → Bool

def direct (array : Brand S) (k : Key) (d : Fields) : Proxies.Direct S Unit := fun h i => do
  guard (array h i)
  let t ← apply (← h.node i) k d
  return (.normal (),h.setNode i t)

def define (array : Brand S) (api : Proxies.Hooks S) (k : Key) (d : Fields) :
    Proxies.Direct S Unit :=
  Proxies.dispatch api .define (direct array k d) (fun _ _ _ _ => none)

def finish (array : Brand S) (api : Proxies.Hooks S) (i : ObjectId) (k : Key) (v : Value)
    (found : Option Descriptor) (h : Heap S) : Option (Outcome S Unit) :=
  match found with
  | none => define array api k (fresh v) h i
  | some (.data _ true ..) => define array api k (only v) h i
  | _ => none

def canWrite : Option Found → Bool
  | none | some ⟨_,.data _ true ..⟩ => true
  | _ => false

def data (array : Brand S) (api : Proxies.Hooks S) (receiver : ObjectId) (k : Key)
    (v : Value) : Proxies.Direct S Unit := fun h i => do
  guard (array h i)
  guard (canWrite (← search h i k h.nodes.length))
  (← Proxies.own api h receiver k).bind (finish array api receiver k v)

def set (array : Brand S) (api : Proxies.Hooks S) (h : Heap S) (i : ObjectId)
    (k : Key) (v : Value) : Option (Outcome S Unit) :=
  Proxies.dispatch api .write (data array api i k v) (fun _ _ _ _ => none) h i

variable {array : Brand S} {api : Proxies.Hooks S} {h a b c : Heap S}
  {i j owner : ObjectId} {k : Key} {v old : Value} {o : Object}

theorem created (live : api.link h i = .live j owner)
    (target : api.link h j = .ordinary)
    (lookup : api.lookup h owner .define = (.normal none,a)) :
    define array api k (fresh v) h i = direct array k (fresh v) a j :=
  Proxies.forwarded live target lookup

theorem updated (live : api.link h i = .live j owner)
    (target : api.link h j = .ordinary)
    (lookup : api.lookup h owner .write = (.normal none,a))
    (valid : array a j = true)
    (found : search a j k a.nodes.length = some (some ⟨j,.data old true e f⟩))
    (next : api.link a i = .live j owner) (plain : api.link a j = .ordinary)
    (second : api.lookup a owner .own = (.normal none,b))
    (node : b.node j = some o) (visible : o.own k = some (.data other true p q))
    (last : api.link b i = .live j owner) (base : api.link b j = .ordinary)
    (third : api.lookup b owner .define = (.normal none,c)) :
    set array api h i k v = direct array k (only v) c j := by
  rw [set,Proxies.forwarded live target lookup,data,valid,found]
  have own : Proxies.own api a i k = some (.normal (some (.data other true p q)),b) := by
    rw [Proxies.own,Proxies.forwarded next plain second,node]
    change some (Completion.normal (o.own k),b) = _
    rw [visible]
  rw [own]
  exact Proxies.forwarded last base third

theorem element_ok {n : Nat} {w : Bool} {d : Fields} {t : Object}
    (size : lengthOf o = some (n,w)) (other : k ≠ lengthKey) :
    apply o k d = some t ↔ Element o n w k d t := by
  rw [apply,size]
  dsimp only [Option.bind]
  rw [ite_eq_right other]
  exact element_iff

theorem length_ok {n : Nat} {w : Bool} {x : Values.Number}
    (size : lengthOf o = some (n,w)) :
    apply o lengthKey (only (.primitive (.number x))) =
      (fromNumber o n w (only (.primitive (.number x))) x).bind
        fun result => if result.1 then some result.2 else none := by
  rw [apply,size]
  rfl

end JsProof.Objects.Arrays.Forward
