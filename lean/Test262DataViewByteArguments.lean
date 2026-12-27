import Test262DataViewByteRead

/-! For an inline object used only for coercion, neither its fresh
identity nor a returned Symbol can escape the index or order argument.
Named hooks instead keep an object identity and an invocation log.
Conversion occurs after brand validation and before checking bounds. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewBytes
open Objects DataViews
open DataViewRange (State Arg Hook Plan)

abbrev V := Objects.Value

structure Method where
  id : ObjectId
  key : Hook
  returned : Values.Datum
  deriving Repr, Lean.ToExpr

structure World where
  scope : State := {}
  methods : List Method := []
  writes : History := []
  deriving Repr, Lean.ToExpr

def factory (s : State) (name : String) (key : Hook) (ret : SearchScripts.Scalar) :
    Option (Method × State) := do
  guard (s.heap.lookup name).isNone
  let id := s.heap.next
  let value ← ret.eval
  let heap := ((s.heap.push .plain).push .function).declare name (.object id)
  return (⟨id,key,value⟩,{s with heap})

def Atom.eval (s : State) : Atom → Option V
  | .arg v => v.eval s
  | .symbol => some (.symbol s.heap.symbols)

def Order.little (s : State) : Order → Option Bool
  | .atom input => do
    match ← input.eval s with
    | .primitive d => return d.truth
    | .object _ | .symbol _ => return true
  | .box input => do let _ ← input.eval s; return true
  | .object => some true

-- The value that reaches ToNumber. Empty objects (including
-- Object(null) and Object(undefined)) yield "[object Object]".
def plainText : V := .primitive (.text (Assignments.ascii "[object Object]"))

def Index.eval (s : State) : Index → Option V
  | .atom input => input.eval s
  | .box input => do
    match ← input.eval s with
    | .primitive .null | .primitive .undef => return plainText
    | value => return value
  | .returning _ input => input.eval s
  | .plain => some plainText
  | .array elements => some (.primitive (.text elements))

theorem order_object (s : State) (a : Atom) {v : V} (found : a.eval s = some v) :
    Order.little s (.box a) = some true ∧ Order.little s .object = some true := by
  rw [Order.little,found];exact ⟨rfl,rfl⟩

theorem hook_primitive (s : State) (method : HookName) (value : Atom) :
    Index.eval s (.returning method value) = value.eval s := rfl

def naturalPlan : Values.Datum → Option (Plan Nat)
  | .big _ => some (.result (.error .typeError))
  | d => do return .result (toIndex (← ArrayScripts.primitiveNumber d))

structure Offset where
  plan : Plan Nat
  called : Option Method

def Offset.resolve (h : World) (i : Index) : Option Offset := do
  let v ← i.eval h.scope
  match v with
  | .primitive d => return ⟨← naturalPlan d,none⟩
  | .symbol _ => return ⟨.result (.error .typeError),none⟩
  | .object id =>
    if let some m := h.methods.find? (fun m => m.id == id) then
      return ⟨← naturalPlan m.returned,some m⟩
    return ⟨← DataViewRange.indexPlan h.scope v,none⟩

def Offset.invoke (s : State) : Option Method → State
  | none => s
  | some m =>
    let first := (m.id,Hook.valueOf) :: s.invoked
    let log := match m.key with
      | .valueOf => first
      | .toString => (m.id,Hook.toString) :: first
    {s with invoked := log}

theorem invoke_log (s : State) (id : ObjectId) (v : Values.Datum) :
    (Offset.invoke s (some ⟨id,.valueOf,v⟩)).invoked = (id,.valueOf) :: s.invoked ∧
    (Offset.invoke s (some ⟨id,.toString,v⟩)).invoked =
      (id,.toString) :: (id,.valueOf) :: s.invoked := ⟨rfl,rfl⟩

structure Arguments where
  receiver : V
  offset : Offset
  value : Plan V
  little : Bool

def Arguments.conversions (a : Arguments) : Conversions State :=
  {index := fun s => a.offset.plan.run (Offset.invoke s a.offset.called)
   value := fun _ => a.value.run
   little := a.little
   observe := State.observe}

def Call.plan (h : World) (c : Call) : Option Arguments := do
  let id ← h.scope.target c.receiver
  guard (DataViewTable.slots h.scope.heap id).isSome
  let index ← Offset.resolve h c.index
  let value ← match c.op.write,c.payload with
    | false,none => some (Plan.result (.ok Objects.Value.undef))
    | true,some v => do DataViewRange.valuePlan h.scope (← v.eval h.scope) c.op.format.big
    | _,_ => none
  return ⟨.object id,index,value,← c.little.little h.scope⟩

end JsProof.Test262.DataViewBytes
