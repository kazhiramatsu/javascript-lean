import Test262PrivateScopeOperation

/-!
Method closures retain the whole environment at class evaluation. Method
slots are installed before fields. In contrast to method definitions,
function-valued fields allocate a fresh identity for each initialization.
A closed function field has no observations beyond calls in this profile.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

structure State where
  heap : Store
  functions : Functions := []
  gates : List (ObjectId × Closure) := []
  deriving Repr

def initial : State := {heap := Classes.empty}

def State.allocate (s : State) (fn : FunctionBody) : ObjectId × State :=
  let (fid,h) := s.heap.allocate {}
  (fid,{s with heap := h, functions := (fid,fn)::s.functions})

inductive Initializer where
  | data (d : Datum)
  | function (d : Datum)
  deriving Repr

structure Side where
  methods : List (String × Slot) := []
  fields : List (String × Initializer) := []
  deriving Repr

structure Plan where
  ctor : ObjectId
  proto : ObjectId
  env : List Scope
  staticSide : Side := {}
  instanceSide : Side := {}
  deriving Repr

def Plan.change (p : Plan) (flag : Bool) (edit : Side → Side) : Plan :=
  if flag then {p with staticSide := edit p.staticSide}
  else {p with instanceSide := edit p.instanceSide}

def Plan.field (p : Plan) (e : Entry) (i : Initializer) : Plan :=
  p.change e.isStatic fun side => {side with fields := side.fields ++ [(e.name,i)]}

def Plan.method (p : Plan) (s : State) (e : Entry) (fn : FunctionBody)
    (slot : ObjectId → Slot) : Plan × State :=
  let (fid,next) := s.allocate fn
  let plan := p.change e.isStatic fun side =>
    {side with methods := side.methods ++ [(e.name,slot fid)]}
  (plan,next)

def Plan.add (p : Plan) (s : State) (e : Entry) : Option (Plan × State) := do
  match e.code with
  | .hidden (.field d) => return (p.field e (.data d),s)
  | .hidden (.callable v) => return (p.field e (.function v),s)
  | .hidden (.method out) => return p.method s e (.literal out) Slot.method
  | .hidden (.getter out) => return p.method s e (.literal out) Slot.getter
  | .hidden (.setter ret) => return p.method s e (.setter ret) Slot.setter
  | .gate body getter =>
    let (fid,h) := s.heap.allocate {}
    let target := if e.isStatic then p.ctor else p.proto
    let desc := if getter then Descriptor.accessor (some fid) none false true
                else .data (.object fid) true false true
    let h ← define h target e.name desc
    return (p,{s with heap := h, gates := (fid,⟨p.env,body⟩)::s.gates})

def Plan.build (p : Plan) (s : State) : List Entry → Option (Plan × State)
  | [] => some (p,s)
  | e :: entries => do
    let (p,next) ← p.add s e
    p.build next entries

def plan (s : State) (outer : List Scope) (entries : List Entry) :
    Option (Plan × State) := do
  let (layout,h) ← links s.heap none
  let p : Plan := {ctor := layout.ctor,proto := layout.proto,
                   env := ⟨layout.ctor,entries⟩::outer}
  p.build {s with heap := h} entries

def initializeOne (owner receiver : ObjectId) (state : State)
    (name : String) (i : Initializer) : Option State := do
  let (slot,s) := match i with
    | .data d => (Slot.field d,state)
    | .function v =>
      let (fid,next) := state.allocate (.literal (.constant v))
      (Slot.method fid,next)
  let (.normal (),h) := install s.heap ⟨receiver,owner,name⟩ slot | none
  return {s with heap := h}

def initializeFields (owner receiver : ObjectId) (s : State) :
    List (String × Initializer) → Option State
  | [] => some s
  | (label,i) :: fields => do
    let next ← initializeOne owner receiver s label i
    initializeFields owner receiver next fields

def Side.run (side : Side) (owner receiver : ObjectId) (s : State) : Option State := do
  let (.normal (),h) := addMethods receiver owner s.heap side.methods | none
  initializeFields owner receiver {s with heap := h} side.fields

theorem methods_before_fields {side : Side} {owner receiver} {s : State} {h}
    (installed : addMethods receiver owner s.heap side.methods = (.normal (),h)) :
    side.run owner receiver s =
      initializeFields owner receiver {s with heap := h} side.fields := by
  rw [Side.run,installed]

theorem callable_fresh {s : State} {label owner receiver value next}
    (ok : initializeOne owner receiver s label (.function value) = some next) :
    findSlot next.heap ⟨receiver,owner,label⟩ = some (.method s.heap.nodes.length) ∧
    lookup s.heap.nodes.length next.functions = some (.literal (.constant value)) := by
  let ns := (s.allocate (.literal (.constant value))).2
  let key : Address := ⟨receiver,owner,label⟩
  change (match install ns.heap key (.method s.heap.nodes.length) with
    | (.normal (),h) => some {ns with heap := h}
    | _ => none) = some next at ok
  rw [install] at ok
  cases old : findSlot ns.heap key with
  | some slot => rw [old] at ok; cases ok
  | none =>
    rw [old] at ok
    cases ok
    constructor
    · exact find_put _ _ _
    · change lookup s.heap.nodes.length
        ((s.heap.nodes.length,FunctionBody.literal (.constant value))::s.functions) = _
      rw [lookup,ite_eq_left rfl]

def SameScope (a b : Plan) : Prop := a.ctor = b.ctor ∧ a.proto = b.proto ∧ a.env = b.env

theorem Plan.change_scope (p : Plan) (flag : Bool) (edit : Side → Side) :
    SameScope (p.change flag edit) p := by
  cases flag <;> exact ⟨rfl,rfl,rfl⟩

theorem Plan.add_scope {p : Plan} {s e out after}
    (ok : p.add s e = some (out,after)) : SameScope out p := by
  rw [Plan.add] at ok
  cases code : e.code with
  | hidden fn =>
    rw [code] at ok
    cases fn <;> cases ok <;> exact Plan.change_scope _ _ _
  | gate body getter =>
    rw [code] at ok
    obtain ⟨h,_,ok⟩ := splitBind ok
    cases ok
    exact ⟨rfl,rfl,rfl⟩

theorem Plan.build_scope {p : Plan} {s entries out after}
    (ok : p.build s entries = some (out,after)) : SameScope out p := by
  induction entries generalizing p s with
  | nil => cases ok; exact ⟨rfl,rfl,rfl⟩
  | cons e rest ih =>
    rw [Plan.build] at ok
    obtain ⟨⟨q,next⟩,add,ok⟩ := splitBind ok
    obtain ⟨ctor,proto,env⟩ := Plan.add_scope add
    obtain ⟨ctor',proto',env'⟩ := ih ok
    exact ⟨ctor'.trans ctor,proto'.trans proto,env'.trans env⟩

theorem links_fresh {h layout next} (ok : links h none = some (layout,next)) :
    layout.ctor = h.nodes.length ∧ layout.proto = h.nodes.length + 1 := by
  rw [links] at ok
  obtain ⟨first,_,ok⟩ := splitBind ok
  obtain ⟨second,_,ok⟩ := splitBind ok
  cases ok
  constructor
  · rfl
  · change (h.nodes ++ [({prototype := none} : Object)]).length = _
    rw [List.length_append]
    rfl

theorem fresh_scope {s outer entries p next} (ok : plan s outer entries = some (p,next)) :
    p.ctor = s.heap.nodes.length ∧ p.proto = s.heap.nodes.length + 1 ∧
    p.env = ⟨p.ctor,entries⟩ :: outer := by
  rw [plan] at ok
  obtain ⟨⟨layout,h⟩,linksOk,ok⟩ := splitBind ok
  obtain ⟨fresh,proto⟩ := links_fresh linksOk
  obtain ⟨ctor,proto',env⟩ := Plan.build_scope ok
  exact ⟨ctor.trans fresh,proto'.trans proto,env.trans
    (congrArg (fun n => Scope.mk n entries :: outer) ctor.symm)⟩
end JsProof.Test262.Classes.PrivateScope
