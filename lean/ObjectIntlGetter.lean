import ObjectIntlOptions

/-!
A projected ordinary options object has no inherited option names. One
accessor is installed either by an object literal (both flags true) or
by a new property descriptor (both false). Prior values must be the
defaults that allow initialization to continue, including the required
DisplayNames type. The callback remains an arbitrary heap transformer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
structure Getter where
  name : Key
  literal : Bool
  seed : Bool
  deriving Repr, Lean.ToExpr

def Getter.before (x : Getter) (proto : ObjectId) : Object :=
  if x.seed then ({ prototype := some proto } : Object).put (field "type") (.fresh language)
  else { prototype := some proto }

def Getter.descriptor (x : Getter) (id : ObjectId) :=
  Descriptor.accessor (some id) none x.literal x.literal

def Getter.bag (x : Getter) (proto id : ObjectId) :=
  (x.before proto).put x.name (x.descriptor id)

/-- Reject redefinitions. Attributes of a pre-existing property would
    have to be preserved if left unspecified. -/
def Getter.newEntry (x : Getter) := !(x.seed && decide (x.name = field "type"))

def Getter.data (x : Getter) (k : Key) : Value :=
  if x.seed = true ∧ k = field "type" then language else .undef

def Getter.reached (x : Getter) (s : Service) : List Key → Bool
  | [] => false
  | k :: ks => if k = x.name then true
    else decide (x.data k = expected s k) && x.reached s ks

variable {S : Type} {h t : Heap S} {i proto id : ObjectId} {x : Getter} {k : Key}

theorem Getter.other (x : Getter) (proto : ObjectId) (k : Key) :
    ((x.before proto).own k = none ∧ x.data k = .undef) ∨
    (x.before proto).own k = some (.fresh (x.data k)) := by
  unfold before data
  cases seed : x.seed with
  | false => exact .inl ⟨rfl,rfl⟩
  | true =>
    by_cases same : k = field "type"
    · subst k
      exact .inr (Object.own_put ..)
    · left
      simp only [ite_true,Object.own_put_other _ same,true_and,same,ite_false,and_true]
      rfl

theorem Getter.fresh (ok : x.newEntry = true) (proto : ObjectId) :
    (x.before proto).own x.name = none := by
  unfold newEntry at ok
  unfold before
  cases seed : x.seed with
  | false => rfl
  | true =>
    have ne : x.name ≠ field "type" := by
      intro eq
      rw [seed,eq] at ok
      cases ok
    simp only [ite_true,Object.own_put_other _ ne]
    rfl

theorem Getter.get_other (bag : h.node i = some (x.bag proto id))
    (absent : h.node proto = some {}) (ne : k ≠ x.name) (call : Calls S) :
    Get call h i k (.object i) 2 (.normal (x.data k),h) := by
  have same : (x.bag proto id).own k = (x.before proto).own k :=
    Object.own_put_other _ ne _
  rcases x.other proto k with ⟨own,v⟩ | own
  · rw [v]
    have linked : (x.bag proto id).prototype = some proto := by
      unfold Getter.bag Getter.before
      split <;> rfl
    exact ⟨none,.parent bag (same.trans own) linked (.missing absent rfl rfl),.absent⟩
  · exact ⟨some ⟨i,.fresh (x.data k)⟩,.own bag (same.trans own),.data⟩

theorem Getter.get_self (bag : h.node i = some (x.bag proto id)) (call : Calls S) :
    Get call h i x.name (.object i) 2 (call id (.object i) [] h) :=
  ⟨some ⟨i,x.descriptor id⟩,.own bag (Object.own_put ..),.getter⟩

theorem Getter.raises {s ks reason} {call : Calls S}
    (ready : x.reached s ks = true) (bag : h.node i = some (x.bag proto id))
    (absent : h.node proto = some {}) (ran : call id (.object i) [] h = (.throwValue reason,t)) :
    Raises s call i x.name reason t ks h := by
  induction ks with
  | nil => cases ready
  | cons k rest ih =>
    rw [reached] at ready
    split at ready
    next isSelf =>
      subst k
      exact .here (ran ▸ Getter.get_self bag call)
    next ne =>
      rw [Bool.and_eq_true] at ready
      have actual := Getter.get_other bag absent ne call
      rw [of_decide_eq_true ready.1] at actual
      exact .later actual (ih ready.2)

end JsProof.Objects.Intl.Options
