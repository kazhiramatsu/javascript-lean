import Test262GeneratorMethodCode

/-!
Each iterator owns its suspended local frame and all waiting callers
of yield*. The fresh realm and the driver's variables are shared across
requests. Iterator and result aliases are excluded from this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

inductive Status where
  | suspendedStart (frame : Frame)
  | suspendedYield (frame : Frame) (parents : List Frame)
  | executing
  | completed
  deriving Repr

structure Reply where
  value : V
  done : Bool
  deriving Repr

def Projection.key : Projection → Key
  | .value => .string (units "value")
  | .done => .string (units "done")

def Reply.project (r : Reply) : Projection → V
  | .value => r.value
  | .done => .primitive (.flag r.done)

def Reply.object (r : Reply) : Object :=
  (({prototype := some 0} : Object).put Projection.value.key (.fresh r.value)).put
    Projection.done.key (.fresh (r.project .done))

theorem Reply.read (r : Reply) (k : Projection) :
    r.object.own k.key = some (.fresh (r.project k)) := by
  cases k with
  | value =>
    rw [Reply.object,Object.own_put_other _ (show Projection.value.key ≠ Projection.done.key by decide)]
    exact Object.own_put ..
  | done => exact Object.own_put ..

inductive Slot where
  | data (v : V)
  | iterator (state : Status)
  | reply (result : Reply)
  deriving Repr

structure Memory where
  strict : Bool
  definitions : List Definition := []
  variables : List (String × Slot) := []
  nextId : Nat := 1
  deriving Repr

def Memory.install (h : Memory) (x : String) (v : Slot) : Memory :=
  {h with variables := (x,v)::h.variables}

def Memory.slot (h : Memory) (x : String) : Option Slot := h.variables.lookup x

def Memory.write (h : Memory) (x : String) (v : Slot) : Option Memory := do
  let _ ← h.slot x
  return h.install x v

def Memory.data (h : Memory) (x : String) : Option V := do
  let .data v ← h.slot x | none
  return v

def Memory.reply (h : Memory) (x : String) : Option Reply := do
  let .reply r ← h.slot x | none
  return r

def Memory.iterator (h : Memory) (x : String) : Option Status := do
  let .iterator s ← h.slot x | none
  return s

def Memory.assign (h : Memory) (x : String) (v : V) : Option Memory := do
  let _ ← h.data x
  return h.install x (.data v)

def Memory.resolve (h : Memory) (p : Path) : Option Definition :=
  h.definitions.find? fun d => decide (d.path = p)

theorem Memory.resolve_path {h p d} (ok : Memory.resolve h p = some d) : d.path = p := by
  rw [Memory.resolve] at ok
  revert ok
  induction h.definitions with
  | nil => intro ok; cases ok
  | cons a ds ih =>
    intro ok
    rw [List.find?_cons] at ok
    split at ok
    · rename_i hit
      cases ok; exact of_decide_eq_true hit
    · exact ih ok

def Input.eval (h : Memory) : Input → Option V
  | .value d => some (.primitive d)
  | .name x => h.data x

def Operand.eval (h : Memory) (f : Frame) : Operand → Option V
  | .value d => some (.primitive d)
  | .slot i => f.slot i
  | .name x =>
    match position x f.params with
    | some i => some (f.formal i)
    | none => h.data x

def Scalar.eval (h : Memory) (f : Frame) : Scalar → Option V
  | .leaf a => a.eval h f
  | .add a b => do plus (← a.eval h f) (← b.eval h f)

def Call.start (h : Memory) (c : Call) : Option Status := do
  let d ← h.resolve c.path
  let args ← c.args.mapM (Input.eval h)
  return .suspendedStart (d.enter h.strict args)

theorem Call.lazy {h c s} (ok : Call.start h c = some s) :
    ∃ d args, h.resolve c.path = some d ∧ d.path = c.path ∧
      c.args.mapM (Input.eval h) = some args ∧ s = .suspendedStart (d.enter h.strict args) := by
  rw [Call.start] at ok
  obtain ⟨d,found,ok⟩ := Defaults.splitBind ok
  obtain ⟨args,values,ok⟩ := Defaults.splitBind ok
  cases ok
  exact ⟨d,args,found,Memory.resolve_path found,values,rfl⟩

structure Running where
  memory : Memory
  frame : Frame
  parents : List Frame
  deriving Repr

inductive Completion where
  | normal (r : Reply)
  | typeError
  deriving Repr

structure Boundary where
  memory : Memory
  state : Status
  result : Completion
  deriving Repr

inductive Move where
  | more (s : Running)
  | exit (r : Boundary)
  deriving Repr

def Frame.push (f : Frame) (v : V) : Frame := {f with stack := v :: f.stack}

def leave (h : Memory) (v : V) : List Frame → Move
  | [] => .exit ⟨h,.completed,.normal ⟨v,true⟩⟩
  | caller::parents => .more ⟨h,caller.push v,parents⟩

def abrupt (h : Memory) : Move := .exit ⟨h,.completed,.typeError⟩
end JsProof.Test262.GeneratorMethod
