import ObjectIntl

/-!
ECMA-402 (2026), the compare and format accessors in §§10, 11 and 16.
Only the identity, callable prototype and capture of the function are
observable here. Locale data inside the initialized service is opaque.
The optional legacy fallback is an effectful continuation. A receiver
with the required internal slot bypasses it, even in a legacy realm.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Intl.Bound

inductive Service where
  | collator | date | number
  deriving Repr, DecidableEq, Lean.ToExpr

def Service.name : Service → String
  | .collator => "Collator"
  | .date => "DateTimeFormat"
  | .number => "NumberFormat"

def Service.key : Service → String
  | .collator => "compare"
  | .date | .number => "format"

structure Instance where
  owner : Service
  cached : Option ObjectId

structure Data where
  instances : ObjectId → Option Instance := fun _ => none
  captures : ObjectId → Option (Service × ObjectId) := fun _ => none

abbrev State := Heap Data
abbrev Fallback := Service → ObjectId → State → Outcome Data Value

def update {α : Type} (f : ObjectId → Option α) (i : ObjectId) (v : α) (j : ObjectId) :=
  if j = i then some v else f j

theorem self {α : Type} (f : ObjectId → Option α) (i : ObjectId) (v : α) :
    update f i v i = some v := ite_eq_left rfl

theorem other {α : Type} {i j : ObjectId} (ne : j ≠ i) (f : ObjectId → Option α) (v : α) :
    update f i v j = f j := ite_eq_right ne

/-- Observable projection of a freshly initialized default service. -/
def create (s : Service) (proto : ObjectId) (h : State) : ObjectId × State :=
  let (i,t) := h.allocate {prototype := some proto}
  (i,{t with extra := {t.extra with instances := update t.extra.instances i ⟨s,none⟩}})

def brand (h : State) : Slots := fun i name =>
  match h.extra.instances i with
  | some entry => entry.owner.name == name
  | none => false

def unwrap (s : Service) (legacy : Bool) (fallback : Fallback)
    (x : Value) (h : State) : Outcome Data Value :=
  if legacy && s != .collator then
    match x with
    | .object i => if brand h i s.name then (.normal x,h) else fallback s i h
    | _ => (.typeError,h)
  else (.normal x,h)

def remember (s : Service) (proto i : ObjectId) (h : State) : ObjectId × State :=
  let (f,u) := h.allocate {prototype := some proto}
  (f,{u with extra := {
    instances := update h.extra.instances i ⟨s,some f⟩
    captures := update h.extra.captures f (s,i) }})

def afterUnwrap (s : Service) (proto : ObjectId) (x : Value) (h : State) :
    Outcome Data Value :=
  match x with
  | .object i =>
    match h.extra.instances i with
    | some entry =>
      if entry.owner = s then
        match entry.cached with
        | some f => (.normal (.object f),h)
        | none => let (f,u) := remember s proto i h; (.normal (.object f),u)
      else (.typeError,h)
    | none => (.typeError,h)
  | _ => (.typeError,h)

def getter (s : Service) (proto : ObjectId) (legacy : Bool) (fallback : Fallback)
    (x : Value) (h : State) : Outcome Data Value :=
  match unwrap s legacy fallback x h with
  | (.normal y,t) => afterUnwrap s proto y t
  | (.typeError,t) => (.typeError,t)
  | (.throwValue e,t) => (.throwValue e,t)

variable {s : Service} {h : State} {i f : ObjectId}

theorem initialized {cache} (hit : h.extra.instances i = some ⟨s,cache⟩) :
    brand h i s.name = true := by
  rw [brand,hit]
  cases s <;> rfl

theorem unchanged {cache} (hit : h.extra.instances i = some ⟨s,cache⟩)
    (legacy : Bool) (fallback : Fallback) :
    unwrap s legacy fallback (.object i) h = (.normal (.object i),h) := by
  unfold unwrap
  split
  · simp only [initialized hit,ite_true]
  · rfl

theorem first (hit : h.extra.instances i = some ⟨s,none⟩) (proto legacy fallback) :
    getter s proto legacy fallback (.object i) h =
      (.normal (.object (remember s proto i h).1),(remember s proto i h).2) := by
  simp only [getter,unchanged hit,afterUnwrap,hit,ite_true]

theorem reused (hit : h.extra.instances i = some ⟨s,some f⟩) (proto legacy fallback) :
    getter s proto legacy fallback (.object i) h = (.normal (.object f),h) := by
  simp only [getter,unchanged hit,afterUnwrap,hit,ite_true]

theorem created (s : Service) (proto : ObjectId) (h : State) :
    let (i,t) := create s proto h
    h.node i = none ∧ t.node i = some {prototype := some proto} ∧
      t.extra.instances i = some ⟨s,none⟩ :=
  ⟨Heap.allocate_fresh h {prototype := some proto},Heap.node_allocate h {prototype := some proto},self ..⟩

theorem remembered (s : Service) (proto i : ObjectId) (h : State) :
    let (f,u) := remember s proto i h
    h.node f = none ∧ u.node f = some {prototype := some proto} ∧
    u.extra.instances i = some ⟨s,some f⟩ ∧ u.extra.captures f = some (s,i) ∧
    (∀ j, j ≠ i → u.extra.instances j = h.extra.instances j) ∧
    (∀ j, j ≠ f → u.extra.captures j = h.extra.captures j) :=
  ⟨Heap.allocate_fresh h {prototype := some proto},Heap.node_allocate h {prototype := some proto},self ..,self ..,
    fun _ ne => other ne _ _,fun _ ne => other ne _ _⟩

theorem incompatible (bad : ∀ cache, h.extra.instances i ≠ some ⟨s,cache⟩) (proto) :
    afterUnwrap s proto (.object i) h = (.typeError,h) := by
  cases hit : h.extra.instances i with
  | none => simp only [afterUnwrap,hit]
  | some entry =>
    have ne : entry.owner ≠ s := by
      intro e
      apply bad entry.cached
      rw [← e]
      exact hit
    simp only [afterUnwrap,hit,ne,ite_false]

theorem primitive (s : Service) (p) (proto legacy fallback) (h : State) :
    getter s proto legacy fallback (.primitive p) h = (.typeError,h) := by
  cases legacy <;> cases s <;> rfl

theorem repeated (hit : h.extra.instances i = some ⟨s,none⟩) (proto legacy fallback) :
    ∃ f t, getter s proto legacy fallback (.object i) h = (.normal (.object f),t) ∧
      h.node f = none ∧ t.extra.captures f = some (s,i) ∧
      ∀ mode other, getter s proto mode other (.object i) t = (.normal (.object f),t) := by
  obtain ⟨fresh,_,cached,captured,_⟩ := remembered s proto i h
  exact ⟨_,_,first hit ..,fresh,captured,fun mode fallback => reused cached proto mode fallback⟩

end JsProof.Objects.Intl.Bound
