import Test262ComputedProperty

/-!
A class evaluates every computed name while installing the methods.
Static and instance initializers are separate queues. Static evaluation
precedes the subsequent construction, which uses the class profile's
ordinary default constructor. Object literal definitions run immediately.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

structure State where
  global : Global
  heap : Store
  deriving Repr

structure Stage where
  global : Global
  heap : Store
  ctor : ObjectId
  proto : ObjectId
  object : Bool
  statics : List Pending := []
  instances : List Pending := []
  deriving Repr

def start (g : Global) : Subject → Option Stage
  | .object _ =>
    let (o,next) := Classes.empty.allocate {}
    some {global := g, heap := next, ctor := o, proto := o, object := true}
  | .classType .. => do
    let (layout,next) ← links Classes.empty none
    return {global := g, heap := next, ctor := layout.ctor, proto := layout.proto, object := false}

def Stage.add (p : Stage) (item : Item) (key : Key) : Option Stage :=
  match item.definition with
  | .function kind value => do
    let target := if item.isStatic then p.ctor else p.proto
    let next ← putMethod p.heap p.ctor target key kind (constantBody value) p.object
    return {p with heap := next}
  | .capture param => do
    let target := if item.isStatic then p.ctor else p.proto
    let next ← putMethod p.heap p.ctor target key (.setter param) captureBody p.object
    return {p with heap := next}
  | .field value =>
    let field : Pending := ⟨key,value⟩
    if p.object then do
      let next ← putField p.heap p.ctor p.ctor field
      return {p with heap := next}
    else if item.isStatic then some {p with statics := p.statics ++ [field]}
    else some {p with instances := p.instances ++ [field]}

def Stage.step (p : Stage) (item : Item) : Option Stage := do
  let (v,next) ← item.key.eval p.global
  let key ← keyOf v
  let after ← p.add item key
  return {after with global := next}

def collect (p : Stage) : List Item → Option Stage
  | [] => some p
  | item :: tail => do
    let next ← p.step item
    collect next tail

/-- The key trace is evaluated strictly from left to right, with one event
    per source element. A write from the previous expression is visible to
    the next one. -/
inductive NameTrace : Global → List Item → List Key → Global → Prop
  | done : NameTrace g [] [] g
  | step : item.key.eval g = some (v,next) → keyOf v = some k →
      NameTrace next rest keys final → NameTrace g (item :: rest) (k :: keys) final

theorem NameTrace.length {g items keys final} (ok : NameTrace g items keys final) :
    items.length = keys.length := by
  induction ok with
  | done => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

theorem step_key {p item next} (ok : Stage.step p item = some next) :
    ∃ v k, item.key.eval p.global = some (v,next.global) ∧ keyOf v = some k := by
  unfold Stage.step at ok
  cases eval : item.key.eval p.global with
  | none => rw [eval] at ok; cases ok
  | some pair =>
    obtain ⟨val,g⟩ := pair
    simp only [eval,Option.bind_eq_bind,Option.bind_some] at ok
    cases converted : keyOf val with
    | none => rw [converted] at ok; cases ok
    | some key =>
      simp only [converted,Option.bind_some] at ok
      cases installed : p.add item key with
      | none => rw [installed] at ok; cases ok
      | some after =>
        rw [installed] at ok
        cases ok
        exact ⟨val,key,rfl,converted⟩

theorem source_order {p items final} (ok : collect p items = some final) :
    ∃ keys, NameTrace p.global items keys final.global := by
  induction items generalizing p with
  | nil => cases ok; exact ⟨[],.done⟩
  | cons item tail ih =>
    cases first : p.step item with
    | none => rw [collect,first] at ok; cases ok
    | some next =>
      rw [collect,first] at ok
      obtain ⟨v,key,eval,read⟩ := step_key first
      obtain ⟨keys,trace⟩ := ih ok
      exact ⟨key :: keys,.step eval read trace⟩

theorem queued (p : Stage) (ordinaryClass : p.object = false) (static : Bool)
    (name : Expression) (value : Initializer) (k : Key) :
    p.add ⟨static,name,.field value⟩ k =
      some (if static then {p with statics := p.statics ++ [⟨k,value⟩]}
        else {p with instances := p.instances ++ [⟨k,value⟩]}) := by
  rw [Stage.add]
  dsimp only
  rw [ordinaryClass]
  cases static <;> rfl

def fields (owner target : ObjectId) (h : Store) : List Pending → Option Store
  | [] => some h
  | f :: fs => do
    let next ← putField h owner target f
    fields owner target next fs

theorem fields_append (owner target : ObjectId) (h : Store) (left right : List Pending) :
    fields owner target h (left ++ right) =
      (fields owner target h left).bind fun next => fields owner target next right := by
  induction left generalizing h with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append,fields,Option.bind_eq_bind]
    cases first : putField h owner target f with
    | none => rfl
    | some after => exact ih after

private def withLocal (h : Store) (name : String) (id : ObjectId) : Store :=
  {h with extra := {h.extra with locals := (name,id) :: h.extra.locals}}

def Stage.register (p : Stage) (name : String) : Store :=
  let installed : Installed := ⟨p.ctor,p.proto,[]⟩
  {p.heap with extra := {p.heap.extra with classes := (name,installed) :: p.heap.extra.classes}}

def Stage.finish (p : Stage) : Subject → Option Store
  | .object name => some (withLocal p.heap name p.ctor)
  | .classType name none _ => fields p.ctor p.ctor (p.register name) p.statics
  | .classType name (some localVar) _ => do
    let initialized ← fields p.ctor p.ctor (p.register name) p.statics
    let (.normal id,after) ← construct (applyCode 1) initialized name | none
    let final ← fields p.ctor id after p.instances
    return withLocal final localVar id

theorem no_instance (p : Stage) (name : String) (decl : Bool) :
    p.finish (.classType name none decl) =
      fields p.ctor p.ctor (p.register name) p.statics := rfl

theorem before_construction {p : Stage} {name localVar isDecl final}
    (ok : p.finish (.classType name (some localVar) isDecl) = some final) :
    ∃ initialized id after done,
      fields p.ctor p.ctor (p.register name) p.statics = some initialized ∧
      construct (applyCode 1) initialized name = some (.normal id,after) ∧
      fields p.ctor id after p.instances = some done ∧
      final = withLocal done localVar id := by
  rw [Stage.finish] at ok
  cases first : fields p.ctor p.ctor (p.register name) p.statics with
  | none => rw [first] at ok; cases ok
  | some h =>
    simp only [first,Option.bind_eq_bind,Option.bind_some] at ok
    cases ctor : construct (applyCode 1) h name with
    | none => rw [ctor] at ok; cases ok
    | some pair =>
      obtain ⟨completion,after⟩ := pair
      cases completion with
      | typeError | throwValue => rw [ctor] at ok; cases ok
      | normal id =>
        simp only [ctor,Option.bind_some] at ok
        cases last : fields p.ctor id after p.instances with
        | none => rw [last] at ok; cases ok
        | some done =>
          rw [last] at ok
          cases ok
          exact ⟨h,id,after,done,rfl,ctor,last,rfl⟩

def Program.prepare (p : Program) : Option State := do
  let initial ← start p.global p.subject
  let stage ← collect initial p.items
  let heap ← stage.finish p.subject
  return ⟨stage.global,heap⟩

end JsProof.Test262.Classes.WithComputed
