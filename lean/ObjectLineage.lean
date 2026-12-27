import ObjectBoxingLaws
import ObjectPrototypeAPI

/-!
ECMA-262 (2025) §§10.1.1, 20.1.2.12, 20.1.3.3 and 28.1.7.
Prototype queries for heaps with ordinary [[GetPrototypeOf]]. Unmodeled
exotic hooks require a separate implementation. A missing node or
exhausted walk returns none. That is never an answer or a JS exception.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Lineage

variable {S : Type} {r : Boxing.Realm S} {h : Heap S} {v : Value}
  {i j : ObjectId} {o : Object} {b : Bool}

def direct (h : Heap S) (i : ObjectId) : Option (Outcome S Value) :=
  (h.node i).bind fun o => some (.normal (Prototypes.encode o.prototype),h)

def reflectGet (h : Heap S) : Value → Option (Outcome S Value)
  | .object i => direct h i
  | _ => some (.typeError,h)

def coerce (r : Boxing.Realm S) (h : Heap S) (v : Value) :
    Option (Outcome S ObjectId) := do
  let t ← Boxing.run r h .valueOf v
  return (t.result,t.heap)

def objectGet (r : Boxing.Realm S) (h : Heap S) (v : Value) :
    Option (Outcome S Value) := do
  let input ← coerce r h v
  input.bind fun j t => direct t j

-- Begin at the prototype, deliberately excluding the object itself.
def contains (h : Heap S) (i j : ObjectId) : Option Bool :=
  (h.node i).bind fun o => Prototypes.walk h j o.prototype h.nodes.length

def isPrototypeOf (r : Boxing.Realm S) (h : Heap S) (receiver : Value) :
    Value → Option (Outcome S Bool)
  | .object i => do
    let owner ← coerce r h receiver
    owner.bind fun j t => do return (.normal (← contains t i j),t)
  | _ => some (.normal false,h)

theorem direct_iff {out : Outcome S Value} :
    direct h i = some out ↔ ∃ o, h.node i = some o ∧
      out = (.normal (Prototypes.encode o.prototype),h) := by
  rw [direct,Assign.bind_some_iff]
  constructor
  · rintro ⟨o,node,eq⟩
    exact ⟨o,node,(Option.some.inj eq).symm⟩
  · rintro ⟨o,node,rfl⟩
    exact ⟨o,node,rfl⟩

theorem object_agrees (r : Boxing.Realm S) (h : Heap S) (i : ObjectId) :
    objectGet r h (.object i) = reflectGet h (.object i) := rfl

theorem reflect_primitive (h : Heap S) (primitive : ∀ i, v ≠ .object i) :
    reflectGet h v = some (.typeError,h) := by
  cases v with
  | object i => exact False.elim (primitive i rfl)
  | _ => rfl

theorem nullish (r : Boxing.Realm S) (h : Heap S) (i : ObjectId)
    (isNullish : v = .undef ∨ v = .primitive .null) :
    objectGet r h v = some (.typeError,h) ∧
    isPrototypeOf r h v (.object i) = some (.typeError,h) := by
  rcases isNullish with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem primitive_first (r : Boxing.Realm S) (h : Heap S) (receiver : Value)
    (primitive : ∀ i, v ≠ .object i) :
    isPrototypeOf r h receiver v = some (.normal false,h) := by
  cases v with
  | object i => exact False.elim (primitive i rfl)
  | _ => rfl

theorem boxed_prototype (proto : Value → Option ObjectId)
    (ok : Assign.wrapper proto v = some o) : o.prototype = proto v := by
  cases v with
  | symbol _ => cases ok; rfl
  | object _ => cases ok
  | primitive x =>
    cases x with
    | undef | null => cases ok
    | text units =>
      rw [Assign.wrapper] at ok
      split at ok
      · cases ok; rfl
      · cases ok
    | _ => cases ok; rfl

theorem primitive_get (r : Boxing.Realm S) (h : Heap S) (supported : Boxing.Boxable v) :
    ∃ i o t, objectGet r h v = some (.normal (Prototypes.encode (r.wrapperPrototype v)),t) ∧
      reflectGet h v = some (.typeError,h) ∧
      Assign.wrapper r.wrapperPrototype v = some o ∧ Boxing.New h o i t ∧
      t.extra = r.remember h.extra i v := by
  obtain ⟨o,i,t,built,exec,made,saved⟩ := Boxing.wrapped r h supported (mode := .valueOf) trivial
  refine ⟨i,o,t,?_,reflect_primitive h ?_,built,made,saved⟩
  · rw [objectGet,coerce,exec]
    change direct t i = _
    exact direct_iff.mpr ⟨o,made.shape,by rw [boxed_prototype _ built]⟩
  · intro id eq
    subst v
    cases supported

theorem reach_iff (node : h.node i = some o) :
    Reach h i j ↔ Prototypes.leads h o.prototype j := by
  constructor
  · intro path
    cases path with
    | edge hit link =>
      cases Option.some.inj (node.symm.trans hit)
      exact ⟨_,link,.inl rfl⟩
    | step hit link tail =>
      cases Option.some.inj (node.symm.trans hit)
      exact ⟨_,link,.inr tail⟩
  · rintro ⟨k,link,same | tail⟩
    · cases same
      exact .edge node link
    · exact .step node link tail

theorem contains_iff (hit : contains h i j = some b) : b = true ↔ Reach h i j := by
  rw [contains,Assign.bind_some_iff] at hit
  obtain ⟨o,node,walk⟩ := hit
  exact (Prototypes.walk_iff walk).trans (reach_iff node).symm

theorem contains_total (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid (some i)) (j : ObjectId) :
    ∃ b, contains h i j = some b ∧ (b = true ↔ Reach h i j) := by
  obtain ⟨o,node⟩ := valid
  obtain ⟨b,path⟩ := Prototypes.walk_total linked acyclic (linked i o node)
    (Nat.le_refl _) j
  have hit : contains h i j = some b := by
    rw [contains,node,Option.bind_some]
    exact path
  exact ⟨b,hit,contains_iff hit⟩

theorem object_test (r : Boxing.Realm S) (hit : contains h i j = some b) :
    isPrototypeOf r h (.object j) (.object i) = some (.normal b,h) ∧
    (b = true ↔ Reach h i j) := by
  refine ⟨?_,contains_iff hit⟩
  change (contains h i j).bind (fun v => some (Completion.normal v,h)) = _
  rw [hit]
  rfl

theorem irreflexive (r : Boxing.Realm S) (linked : h.Linked) (acyclic : h.Acyclic)
    (valid : h.Valid (some i)) :
    isPrototypeOf r h (.object i) (.object i) = some (.normal false,h) := by
  obtain ⟨b,hit,spec⟩ := contains_total linked acyclic valid i
  cases b with
  | false => exact (object_test r hit).1
  | true => exact False.elim (acyclic i (spec.mp rfl))

-- Allocating a new object cannot insert it into an already linked chain.
theorem preserved_path {t : Heap S}
    (kept : ∀ k old, h.node k = some old → t.node k = some old)
    (linked : h.Linked) (valid : h.Valid (some i)) (path : Reach t i j) :
    Reach h i j := by
  induction path with
  | edge hit link =>
    obtain ⟨a,node⟩ := valid
    cases Option.some.inj ((kept _ _ node).symm.trans hit)
    exact .edge node link
  | step hit link _ ih =>
    obtain ⟨a,node⟩ := valid
    cases Option.some.inj ((kept _ _ node).symm.trans hit)
    have next := linked _ _ node
    rw [link] at next
    exact .step node link (ih next)

theorem fresh_miss {t : Heap S} (made : Boxing.New h o j t)
    (linked : h.Linked) (valid : h.Valid (some i)) (hit : contains t i j = some b) :
    b = false := by
  cases b with
  | false => rfl
  | true =>
    have path := preserved_path made.kept linked valid ((contains_iff hit).mp rfl)
    obtain ⟨_,node⟩ := path.valid linked
    rw [made.fresh] at node
    cases node

theorem primitive_receiver {t : Heap S} (linked : h.Linked) (valid : h.Valid (some i))
    (supported : Boxing.Boxable v)
    (observed : isPrototypeOf r h v (.object i) = some (.normal b,t)) :
    b = false ∧ ∃ o j, Assign.wrapper r.wrapperPrototype v = some o ∧ Boxing.New h o j t := by
  obtain ⟨o,j,u,built,exec,made,_⟩ := Boxing.wrapped r h supported (mode := .valueOf) trivial
  rw [isPrototypeOf,coerce,exec] at observed
  change (contains u i j).bind (fun v => some (Completion.normal v,u)) = _ at observed
  obtain ⟨_,hit,eq⟩ := Assign.bind_some_iff.mp observed
  cases eq
  exact ⟨fresh_miss made linked valid hit,o,j,built,made⟩

end JsProof.Objects.Lineage
