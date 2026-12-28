import ObjectKeyedConsume

/-!
ECMA-262 2025 §§24.1 and 24.2. Every Value can serve as a strong
collection key, including NaN, either zero and fresh object identities.
A constructor adder and all later method calls operate on the same slot.
Deletion leaves a hole. Re-insertion appends a new live entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace RoundTrip
abbrev Action := Request × Value

def count (n : Nat) := Value.primitive (.number (.ofNat n))
def flag (b : Bool) := Value.primitive (.flag b)

inductive Trace (reg : Registered) (kind : Kind) (id : ObjectId) :
    Table → List Action → Table → Prop
  | done : Trace reg kind id xs [] xs
  | next : Executes reg kind id xs q ⟨.normal r,ys⟩ →
      Trace reg kind id ys qs zs → Trace reg kind id xs ((q,r)::qs) zs

variable {reg : Registered} {b : Kind} {id : ObjectId} {xs ys zs : Table} {qs : List Action}

theorem Trace.unique (left : Trace reg b id xs qs ys) (right : Trace reg b id xs qs zs) :
    ys = zs := by
  induction left with
  | done => cases right;rfl
  | next step _ ih =>
    cases right with
    | next step' tail => cases step.deterministic step'; exact ih tail

theorem Trace.valid (ok : Trace reg b id xs qs zs) (start : Valid reg b xs) : Valid reg b zs := by
  induction ok with
  | done => exact start
  | next step _ ih => exact ih (step.preserves start)

def singleton (k v : Value) : Table := [some ⟨canonical k,v⟩]

def mapActions (id : ObjectId) (x : Value) : List Action :=
  [(.store x x,.object id),(.size,count 1),(.has x,flag true),(.get x,x),
   (.remove x,flag true),(.size,count 0),(.has x,flag false),
   (.store x x,.object id),(.size,count 1),(.has x,flag true),(.get x,x)]

def setActions (id : ObjectId) (x : Value) : List Action :=
  [(.store x .undef,.object id),(.store x .undef,.object id),
   (.size,count 1),(.has x,flag true),(.remove x,flag true),(.size,count 0),
   (.store x .undef,.object id),(.has x,flag true),(.size,count 1)]

theorem singleton_hit (strong : b.weak = false) (x v : Value) :
    search reg b (singleton x v) x = some v := by
  rw [search,strong_key strong]
  exact lookup_write _ _ []

theorem hole_hit (strong : b.weak = false) (x v : Value) :
    search reg b (none::singleton x v) x = some v := by
  rw [search,strong_key strong]
  exact lookup_write _ _ [none]

theorem erased (strong : b.weak = false) (x v : Value) :
    Executes reg b id (singleton x v) (.remove x) ⟨.normal (flag true),[none]⟩ := by
  have ok := Executes.erased (reg := reg) (id := id) (kind := b)
    (strong_key strong reg x) (lookup_write (canonical x) v [])
  rw [write,erase,ite_eq_left (by rfl)] at ok
  exact ok

theorem replaced (strong : b.weak = false) (x old v : Value) :
    Executes reg b id (singleton x old) (.store x v)
      ⟨.normal (.object id),singleton x (recorded b (canonical x) v)⟩ := by
  have ok := Executes.stored (reg := reg) (id := id) (kind := b) (xs := singleton x old)
    (v := v) (strong_key strong reg x)
  rw [singleton,write,ite_eq_left (by rfl)] at ok
  exact ok

theorem map_round_trip (reg : Registered) (id : ObjectId) (x : Value) :
    Trace reg .map id [] (mapActions id x) (none::singleton x x) := by
  exact .next (.stored rfl)
    (.next (.size rfl)
    (.next (.has (singleton_hit rfl x x))
    (.next (.get rfl (singleton_hit rfl x x))
    (.next (erased rfl x x)
    (.next (.size rfl)
    (.next (.has (o := none) rfl)
    (.next (.stored rfl)
    (.next (.size rfl)
    (.next (.has (hole_hit rfl x x))
    (.next (.get rfl (hole_hit rfl x x)) .done))))))))))

theorem set_round_trip (reg : Registered) (id : ObjectId) (x : Value) :
    Trace reg .set id [] (setActions id x) (none::singleton x (canonical x)) := by
  exact .next (.stored rfl)
    (.next (replaced rfl x (canonical x) .undef)
    (.next (.size rfl)
    (.next (.has (singleton_hit rfl x (canonical x)))
    (.next (erased rfl x (canonical x))
    (.next (.size rfl)
    (.next (.stored rfl)
    (.next (.has (hole_hit rfl x (canonical x)))
    (.next (.size rfl) .done))))))))


theorem map_constructor (read : Read) (pair : ObjectId) (x : Value)
    (first : read pair (Assign.indexKey 0) = some x)
    (second : read pair (Assign.indexKey 1) = some x) :
    Consumes read reg .map id [] [.object pair] (singleton x x) :=
  .step (.pair rfl first second) (.stored rfl) .empty

theorem set_constructor (read : Read) (x : Value) :
    Consumes read reg .set id [] [x,x] (singleton x (canonical x)) :=
  .step (.single rfl) (.stored rfl)
    (.step (.single rfl) (replaced rfl x (canonical x) .undef) .empty)

theorem Trace.append {rs : List Action}
    (left : Trace reg b id xs qs ys) (right : Trace reg b id ys rs zs) :
    Trace reg b id xs (qs ++ rs) zs := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

end RoundTrip

end JsProof.Objects.Keyed
