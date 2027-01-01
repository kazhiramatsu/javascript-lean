import FlowAsyncYieldStarState

/-! Primitive Get and Call use the profile's existing accessors and
    receiver identities. The iterator-result read visits done before
    value, even when done is true. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)

open AsyncYieldStar (key)

def data {A : Type} (k : Data → Code A) : Code A := .read fun s => k s.data

def heapAction {A : Type} (f : Heap → Option (A × Heap)) : Code A :=
  data fun d => fetch (f d.heap) fun pair =>
    store {d with heap := pair.2} (.done pair.1)

def get (s : Setup) (id : Nat) (k : Objects.Key) : Code Objects.Value :=
  heapAction fun h => AsyncYieldStar.read s h id k

def call (s : Setup) (fn id : Nat) (args : List Objects.Value) : Code Objects.Value :=
  heapAction fun h => AsyncYieldStar.call s h fn id args

def inspect (s : Setup) (id : Nat) : Code Reply :=
  (get s id (key "done")).bind fun
  | .primitive (.flag done) =>
    (get s id (key "value")).bind fun
    | .primitive (.text v) => .done ⟨v,done⟩
    | _ => .blocked "non-text iterator value"
  | _ => .blocked "non-boolean iterator done"

variable {A B : Type} {m : System} {d : Data}

theorem Yields.data {k : Data → Code A} {out : Option (Data × A)}
    (h : Yields m (k d) d out) : Yields m (data k) d out := Yields.read h

theorem Touches.data {k : Data → Code A} {op : Option (A × Heap)}
    (h : Touches m (k d) d op) : Touches m (data k) d op :=
  fun {_ _ _} => Runs.read_iff.trans h

theorem Touches.fetch {x : Option B} {k : B → Code A} {f : B → Option (A × Heap)}
    (ok : ∀ b, Touches m (k b) d (f b)) :
    Touches m (fetch x k) d (x >>= f) := by
  cases x with
  | none => exact fail
  | some v => exact ok v

theorem heap_exact (f : Heap → Option (A × Heap)) :
    Touches m (heapAction f) d (f d.heap) := by
  apply Touches.data
  intro q t a
  cases f d.heap with
  | none => exact Touches.fail
  | some pair =>
    obtain ⟨v,h⟩ := pair
    rw [fetch,store,Runs.read_iff,Runs.write_iff]
    constructor
    · intro done; cases done; exact ⟨h,rfl,rfl⟩
    · rintro ⟨_,eq,rfl⟩; cases eq; exact .done

theorem get_exact (s : Setup) (id : Nat) (k : Objects.Key) :
    Touches m (get s id k) d (AsyncYieldStar.read s d.heap id k) := heap_exact _

theorem call_exact (s : Setup) (fn id : Nat) (args : List Objects.Value) :
    Touches m (call s fn id args) d (AsyncYieldStar.call s d.heap fn id args) := heap_exact _

theorem inspect_exact (s : Setup) (id : Nat) :
    Touches m (inspect s id) d (AsyncYieldStar.inspect s d.heap id) := by
  unfold inspect AsyncYieldStar.inspect
  apply Touches.bind (get_exact _ _ _)
  intro done h
  cases done with
  | primitive v =>
    cases v with
    | flag =>
      apply Touches.bind (get_exact _ _ _)
      intro value t
      cases value with
      | primitive v => cases v <;> first | exact Touches.fail | exact Touches.done
      | _ => exact Touches.fail
    | _ => exact Touches.fail
  | _ => exact Touches.fail

end JsProof.Test262.AsyncYieldStarComposition
