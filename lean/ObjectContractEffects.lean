import ObjectContractExit
import ObjectFrame

/-!
Ordinary properties, ECMA-262 §§10.1.8–10.1.9. A write can have a
different base and receiver. Only data writes support the usual read-back
law. An accessor is a call, even if the enclosing assignment throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Logic

variable {S B : Type} {calls : Calls S} {base receiver fuel : Nat}
  {v err : Value} {key : Key} {h t u : Heap S}

def assign (calls : Calls S) (base : Nat) (key : Key) (v : Value) (receiver fuel : Nat) :
    Action (Heap S) Value :=
  fun s => strictSet calls s base key v (.object receiver) fuel

def load (calls : Calls S) (receiver : Nat) (key : Key) (fuel : Nat) :
    Action (Heap S) Value :=
  fun s => get calls s receiver key (.object receiver) fuel

def writeRead (calls : Calls S) (base : Nat) (key : Key) (v : Value) (receiver fuel : Nat) :=
  bind (assign calls base key v receiver fuel) fun _ => load calls receiver key 1

def NoSetter (h : Heap S) (base : Nat) (key : Key) (fuel : Nat) :=
  ∀ owner g f e c, ¬ Search h base key fuel (some ⟨owner,.accessor g (some f) e c⟩)

def StoredOrRefused (h : Heap S) (receiver : Nat) (key : Key) (v : Value) :
    Post (Heap S) Value
  | .normal result,t => result = v ∧ Commit h key v (.object receiver) t
  | .typeError,t => t = h
  | .throwValue _,_ => False

theorem assign_contract {w : Outcome S Bool}
    (step : Set calls h base key v (.object receiver) fuel w)
    (plain : NoSetter h base key fuel) :
    wp (assign calls base key v receiver fuel) (StoredOrRefused h receiver key v) h := by
  rcases step.effects with refused | ⟨out,stored,eq⟩ | ⟨owner,g,f,e,c,hit,_⟩
  · cases refused
    exact ⟨.typeError,h,step.strict_refused,rfl⟩
  · cases eq
    exact ⟨.normal v,out,step.strict_success,rfl,stored⟩
  · exact False.elim (plain owner g f e c hit)

theorem read_after_write {w : Outcome S Bool}
    (step : Set calls h base key v (.object receiver) fuel w)
    (plain : NoSetter h base key fuel) :
    wp (writeRead calls base key v receiver fuel) (StoredOrRefused h receiver key v) h := by
  obtain ⟨c,t,done,ok⟩ := assign_contract step plain
  apply wp.bind_iff.mpr
  refine ⟨_,_,done,?_⟩
  cases c with
  | normal result =>
    obtain ⟨_,stored⟩ := ok
    exact ⟨.normal v,t,stored.read_back calls (.object receiver) 0,rfl,stored⟩
  | typeError => exact ok
  | throwValue => exact False.elim ok

theorem preserved_lookup {other : Key} {i depth : Nat} {hit : Option Found} {c : Completion Value}
    (before : Search h i other depth hit) (different : other ≠ key)
    (ok : StoredOrRefused h receiver key v c t) :
    Search t i other depth hit ∧ t.extra = h.extra := by
  cases c with
  | normal result => exact ⟨ok.2.search different before,ok.2.frame.1⟩
  | typeError => change t = h at ok; cases ok; exact ⟨before,rfl⟩
  | throwValue => exact False.elim ok

theorem setter_interrupts {later : Value → Action (Heap S) B}
    (step : Set calls h base key v (.object receiver) fuel (.throwValue err,t)) :
    (∃ f, calls f (.object receiver) [v] h = (.throwValue err,t)) ∧
    bind (assign calls base key v receiver fuel) later h = some (.throwValue err,t) := by
  refine ⟨step.throw_origin,?_⟩
  rw [bind,assign,step.strict]
  rfl

theorem getter_cleanup {f : Action (Heap S) B} {b : Completion B}
    (read : Get calls h receiver key (.object receiver) fuel (.throwValue err,t))
    (finished : f t = some (b,u)) :
    (∃ g, calls g (.object receiver) [] h = (.throwValue err,t)) ∧
    cleanup (load calls receiver key fuel) f h = some (overrideWith (.throwValue err) b,u) :=
  ⟨read.throw_origin,cleanup_result (get_iff.mp read) finished⟩

end JsProof.Objects.Logic
