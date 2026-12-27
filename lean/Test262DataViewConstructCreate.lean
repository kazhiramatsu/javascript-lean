import Test262DataViewConstructInput

/-! GetPrototypeFromConstructor in a single pristine realm. The
bound function and the plain ordinary function are constructible.
The function used as newTarget is not invoked by Reflect.construct. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConstruct
open Objects DataViews Construction Resizable

inductive Constructible : Target → Prop where
  | ordinary : Constructors.Constructible .ordinary → Constructible (.write obj)
  | bound : Constructors.Constructible .ordinary → Constructible (.getter a)

theorem new_target (fn : Target) : Constructible fn := by
  cases fn with
  | write _ => exact .ordinary .ordinary
  | getter _ => exact .bound .ordinary

def choose : Objects.Value → ObjectId
  | .object id => id
  | _ => defaultProto

def allocate (h : State) (v : Objects.Value) : Except DataViews.Error Created × State :=
  let proto := choose v
  let (id,t) := h.allocate (parent proto)
  (.ok ⟨id,proto⟩,t)

def create (p : Program) (resources : Bool) : Allocate State := fun h =>
  match property p resources h with
  | some (.normal v,t) => allocate t v
  | some (.throwValue v,t) => (.error (.thrown v),t)
  | some (.typeError,t) => (.error .typeError,t)
  | none => (.error .typeError,h)

abbrev execute (p : Program) (resources : Bool) :=
  run (input p resources) (create p resources) p.heap

theorem fresh {h t : State} {v : Objects.Value} {a : Created} (done : allocate h v = (.ok a,t)) :
    a.prototype = choose v ∧ h.node a.object = none ∧
    t.node a.object = some (parent (choose v)) ∧ t.extra = h.extra := by
  cases done
  exact ⟨rfl,h.allocate_fresh (parent (choose v)),h.node_allocate (parent (choose v)),rfl⟩

theorem get_present (p : Program) (r : Region) (resources : Bool) :
    ∃ out, Get (dispatch p resources) (projection (installed p.target) r)
      target protoKey (.object target) 1 out := by
  cases kind : p.target with
  | write obj => rw [← kind];exact ⟨_,data_get kind r resources⟩
  | getter a => rw [← kind];exact ⟨_,getter_get kind r resources⟩

theorem create_from_get {p : Program} {resources : Bool} {h t : State} {v : Objects.Value}
    (got : Get (dispatch p resources) h target protoKey (.object target) 1 (.normal v,t)) :
    create p resources h = allocate t v := by
  rw [create,property,get_iff.mp got]

theorem create_data {p : Program} (kind : p.target = .write obj) (resources : Bool) :
    create p resources p.prepared = allocate p.prepared (replacement obj) :=
  create_from_get (data_get kind _ resources)

theorem throws {p : Program} (ok : p.valid = true) (fits : p.range ≤ p.initial)
    (kind : p.target = .getter .raise) (resources : Bool) :
    execute p resources = (.error (.prototype (.thrown (.object exception))),
      {p.prepared with extra := {p.prepared.extra with reads := 1}}) := by
  apply constructs_iff.mpr
  apply Constructs.abrupt (before_getter ok resources fits)
  have got := getter_get kind p.prepared.extra resources
  change Get _ p.prepared _ _ _ _ _ at got
  rw [create,property,get_iff.mp got];rfl

def detachedState (p : Program) :=
  {p.prepared with extra := {p.prepared.extra with reads := 1, detached := true}}

theorem detached_result {p : Program} (ok : p.valid = true) (fits : p.range ≤ p.initial)
    (kind : p.target = .getter .detach) (resources : Bool) :
    execute p resources = (.error .detachedAfter,
      ((detachedState p).allocate (parent defaultProto)).2) := by
  have got := getter_get kind p.prepared.extra resources
  have made : create p resources p.prepared = allocate (detachedState p) (.object defaultProto) :=
    create_from_get got
  exact after_detach (a := ⟨p.prepared.nodes.length,defaultProto⟩)
    (before_getter ok resources fits) made rfl

def resizedState (p : Program) (n : Nat) (yes no : Option Answer) (resources : Bool) : State :=
  {p.prepared with extra := update {p.prepared.extra with reads := 1} n resources yes no}

theorem get_resize {p : Program} (kind : p.target = .getter (.resize n yes no))
    (resources : Bool) :
    let t := resizedState p n yes no resources
    create p resources p.prepared = allocate t .undef ∧
    t.extra.reads = 1 ∧ t.extra.called = p.viaObject ∧
    ∃ ok, Resize buffer p.start.block n resources (ok,t.extra.block) ∧
      t.extra.expected = if ok then yes else no := by
  refine ⟨create_from_get (getter_get kind p.prepared.extra resources),rfl,rfl,?_⟩
  exact ⟨(resize buffer p.start.block n resources).1,resize_iff.mp rfl,rfl⟩

theorem resize_result {p : Program} (ok : p.valid = true) (fits : p.range ≤ p.initial)
    (kind : p.target = .getter (.resize n yes no)) (resources : Bool) :
    let t := resizedState p n yes no resources
    let a := (t.allocate (parent defaultProto))
    execute p resources =
      (install p.plan ⟨a.1,defaultProto⟩ (.live t.extra.block.size),a.2) := by
  have made := (get_resize kind resources).1
  rw [execute,run,begins_iff.mpr (before_getter ok resources fits)]
  dsimp only
  rw [made]
  rfl

end JsProof.Test262.DataViewConstruct
