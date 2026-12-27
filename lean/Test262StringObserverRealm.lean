import Test262StringObserverState

/-! The schema of the factory and the actual arguments are read
separately. Each instance receives fresh method identities and actual
captured values. The log is untouched until one of those methods runs. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringObserver
open Objects
open Values (Datum Text)
open Conversion (toStringKey valueOfKey)

inductive Slot where
  | name | first | second
  deriving Repr, Lean.ToExpr

structure Body where
  marker : Text
  slot : Slot
  deriving Repr, Lean.ToExpr

structure Factory where
  text : Body
  value : Body
  deriving Repr, Lean.ToExpr

inductive Input where
  | primitive (value : Datum)
  | empty
  deriving Repr, Lean.ToExpr

structure Decl where
  localName : String
  name : Text
  first : Input
  second : Input
  deriving Repr, Lean.ToExpr

structure Capture where
  name : Text
  first : Objects.Value
  second : Objects.Value

def Input.eval (h : World) : Input → Objects.Value × World
  | .primitive d => (.primitive d,h)
  | .empty =>
    let (j,t) := h.allocate {prototype := some 0}
    (.object j,t)

def Capture.read (c : Capture) : Slot → Objects.Value
  | .name => .primitive (.text c.name)
  | .first => c.first
  | .second => c.second

def Body.close (body : Body) (owner : ObjectId) (key : Key) (args : Capture) : Closure :=
  ⟨owner,key,body.marker,args.name,args.read body.slot⟩

def receiver (i : ObjectId) : Object :=
  {prototype := some 0,properties :=
    [(toStringKey,.fresh (.object (i+1))),(valueOfKey,.fresh (.object (i+2)))]}

def install (h : World) (alias : String) (f : Factory) (args : Capture) : World :=
  let i := h.nodes.length
  let t := (((h.allocate (receiver i)).2.allocate {}).2.allocate {}).2
  { t with
    extra.locals := (alias,i) :: h.extra.locals
    extra.bodies := (i+1,f.text.close i toStringKey args) ::
      (i+2,f.value.close i valueOfKey args) :: h.extra.bodies }

def create (f : Factory) (h : World) (d : Decl) : World :=
  let (a,t) := d.first.eval h
  let (b,u) := d.second.eval t
  install u d.localName f ⟨d.name,a,b⟩

def instantiate (f : Factory) (h : World) : List Decl → World
  | [] => h
  | d :: rest => instantiate f (create f h d) rest

def initial (log : Text) : World := ⟨[{}],{log}⟩

def resolve (h : World) (name : String) :=
  (h.extra.locals.find? (fun entry => entry.1 == name)).map Prod.snd

def args (h : World) : List String → Option (List Objects.Value)
  | [] => some []
  | name :: names => do
    let i ← resolve h name
    return .object i :: (← args h names)

theorem installed (h : World) (alias : String) (f : Factory) (args : Capture) :
    let i := h.nodes.length
    let t := install h alias f args
    h.node i = none ∧ t.node i = some (receiver i) ∧ resolve t alias = some i ∧
      lookup t i toStringKey = some (.normal (.object (i+1)),t) ∧
      lookup t i valueOfKey = some (.normal (.object (i+2)),t) := by
  dsimp only
  have node : (install h alias f args).node h.nodes.length = some (receiver h.nodes.length) :=
    Heap.allocate_preserves (Heap.allocate_preserves
      (h.node_allocate (receiver h.nodes.length)) {}) {}
  refine ⟨h.allocate_fresh (receiver h.nodes.length),node,?_,?_,?_⟩
  · rw [resolve,install]
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [show (alias == alias) = true from decide_eq_true rfl]
    rfl
  · rw [lookup,search,node];rfl
  · rw [lookup,search,node];rfl

theorem closed (h : World) (alias : String) (f : Factory) (args : Capture) :
    let i := h.nodes.length
    let t := install h alias f args
    ownMethod t (i+1) = some (f.text.close i toStringKey args) ∧
      ownMethod t (i+2) = some (f.value.close i valueOfKey args) := by
  dsimp only
  have first : (h.nodes.length+1 == h.nodes.length+1) = true := decide_eq_true rfl
  have second : (h.nodes.length+2 == h.nodes.length+2) = true := decide_eq_true rfl
  have diff : (h.nodes.length+1 == h.nodes.length+2) = false :=
    decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self _))
  constructor
  · rw [ownMethod,install]
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [first];rfl
  · rw [ownMethod,install]
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [diff]
    dsimp only
    rw [List.find?_cons]
    dsimp only
    rw [second];rfl

theorem created_log (f : Factory) (h : World) (d : Decl) : (create f h d).extra.log = h.extra.log := by
  obtain ⟨alias,name,a,b⟩ := d
  cases a <;> cases b <;> rfl

theorem setup_log (f : Factory) (h : World) (ds : List Decl) :
    (instantiate f h ds).extra.log = h.extra.log := by
  induction ds generalizing h with
  | nil => rfl
  | cons d ds ih => rw [instantiate,ih,created_log]

end JsProof.Test262.StringObserver
