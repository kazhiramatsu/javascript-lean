import Test262AsyncYieldStar
import FlowJobQueue
import FlowSeries

/-! Two kinds of synchronous fragment. Getter and call programs change
    only the heap. A generator fragment may also update its active
    request and phase, but the FIFO changes only through issued commands. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


abbrev Code := Flow.Plan World AsyncYieldStar.Program (List Job)
abbrev System := Flow.System World AsyncYieldStar.Program (List Job)

variable {A B : Type} {m : System} {d u : Data} {p : Code A} {out : Option (Data × A)}
  {op : Option (A × Heap)}

def Yields (m : System) (p : Code A) (d : Data) (out : Option (Data × A)) : Prop :=
  ∀ {q t a}, Runs m p ⟨d,q⟩ a t ↔ out = some (t.data,a) ∧ t.tasks = q

def Touches (m : System) (p : Code A) (d : Data) (op : Option (A × Heap)) : Prop :=
  ∀ {q t a}, Runs m p ⟨d,q⟩ a t ↔
    ∃ h, op = some (a,h) ∧ t = ⟨{d with heap := h},q⟩

def store (u : Data) (p : Code A) : Code A :=
  .read fun s => .write {s with data := u} p

def fetch (x : Option B) (k : B → Code A) : Code A :=
  match x with
  | some v => k v
  | none => .blocked "missing delegate input"

def demand (ok : Prop) [Decidable ok] (p : Code A) : Code A :=
  if ok then p else .blocked "invalid delegate state"

theorem Yields.fail {why : String} : Yields (A := A) m (.blocked why) d none := by
  intro q t a
  constructor
  · intro bad; cases bad
  · rintro ⟨bad,_⟩; cases bad

theorem Yields.done {a : A} : Yields m (.done a) d (some (d,a)) := by
  rintro q ⟨u,r⟩ v
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨eq,rfl⟩; cases eq; exact .done

theorem Yields.read {k : Data → Code A} (h : Yields m (k d) d out) :
    Yields m (.read fun s => k s.data) d out := fun {_ _ _} => Runs.read_iff.trans h

theorem Yields.store (h : Yields m p u out) : Yields m (store u p) d out :=
  fun {_ _ _} => Runs.read_iff.trans (Runs.write_iff.trans h)

theorem Yields.fetch {x : Option B} {k : B → Code A} {f : B → Option (Data × A)}
    (ok : ∀ v, Yields m (k v) d (f v)) :
    Yields m (fetch x k) d (x >>= f) := by
  cases x with
  | none => exact fail
  | some v => exact ok v

theorem Yields.demand {ok : Prop} [Decidable ok] (h : ok → Yields m p d out) :
    Yields m (demand ok p) d (do guard ok; out) := by
  unfold AsyncYieldStarComposition.demand guard
  by_cases proof : ok
  · rw [ite_eq_left proof,ite_eq_left proof]
    exact h proof
  · rw [ite_eq_right proof,ite_eq_right proof]
    exact fail

theorem Yields.bind {k : A → Code B} {f : Data × A → Option (Data × B)}
    (head : Yields m p d out) (body : ∀ v u, Yields m (k v) u (f (u,v))) :
    Yields m (p.bind k) d (out >>= f) := by
  intro q t a
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,⟨u,r⟩,first,rest⟩
    obtain ⟨eq,same⟩ := head.mp first
    change r = q at same
    cases same
    rw [eq]
    exact (body v u).mp rest
  · cases eq : out with
    | none => rintro ⟨bad,_⟩; cases bad
    | some pair =>
      obtain ⟨u,v⟩ := pair
      exact fun h => ⟨v,⟨u,q⟩,head.mpr ⟨eq,rfl⟩,(body v u).mpr h⟩

theorem Touches.fail {why : String} : Touches (A := A) m (.blocked why) d none := by
  intro q t a
  constructor
  · intro bad; cases bad
  · rintro ⟨_,bad,_⟩; cases bad

theorem Touches.done {a : A} : Touches m (.done a) d (some (a,d.heap)) := by
  intro q t v
  constructor
  · intro h; cases h; exact ⟨_,rfl,rfl⟩
  · rintro ⟨h,eq,rfl⟩; cases eq; exact .done

theorem Touches.bind {k : A → Code B} {f : A × Heap → Option (B × Heap)}
    (head : Touches m p d op)
    (body : ∀ v h, Touches m (k v) {d with heap := h} (f (v,h))) :
    Touches m (p.bind k) d (op >>= f) := by
  intro q t a
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,rest⟩
    obtain ⟨h,eq,rfl⟩ := head.mp first
    rw [eq]
    exact (body v h).mp rest
  · cases eq : op with
    | none => rintro ⟨_,bad,_⟩; cases bad
    | some pair =>
      obtain ⟨v,h⟩ := pair
      exact fun result => ⟨v,_,head.mpr ⟨h,eq,rfl⟩,(body v h).mpr result⟩

theorem Touches.continueWith {k : A → Code B} {f : A × Heap → Option (Data × B)}
    (head : Touches m p d op)
    (body : ∀ v h, Yields m (k v) {d with heap := h} (f (v,h))) :
    Yields m (p.bind k) d (op >>= f) := by
  intro q t a
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨v,u,first,rest⟩
    obtain ⟨h,eq,rfl⟩ := head.mp first
    rw [eq]
    exact (body v h).mp rest
  · cases eq : op with
    | none => rintro ⟨bad,_⟩; cases bad
    | some pair =>
      obtain ⟨v,h⟩ := pair
      exact fun result => ⟨v,_,head.mpr ⟨h,eq,rfl⟩,(body v h).mpr result⟩

end JsProof.Test262.AsyncYieldStarComposition
