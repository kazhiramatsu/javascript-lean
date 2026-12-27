import Test262DataViewRangeRead

/-! Separate pure argument evaluation from effectful coercion. A plan
describes a conversion without calling its hook. Only the ordered steps
of GetViewValue or SetViewValue can run a plan. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewRange
open Objects DataViews TypedArrayBrands

inductive Plan (α : Type) where
  | result (reply : Except DataViews.Error α)
  | poison (id : ObjectId) (method : Hook)

-- Invocations are stored in reverse chronological order. In the
-- toString case the default valueOf first returns the receiver itself.
def State.poison (h : State) (id : ObjectId) (method : Hook) : State :=
  let calls := (id,.valueOf) :: h.invoked
  let all := match method with
    | .valueOf => calls
    | .toString => (id,.toString) :: calls
  {h with heap := h.heap.push .plain, exceptions := h.heap.next :: h.exceptions, invoked := all}

def Plan.run : Plan α → Conversion State α
  | .result reply => fun h => (reply,h)
  | .poison id method =>
    fun h => (.error (.thrown (.object h.heap.next)),h.poison id method)

theorem poison_value (h : State) (id : ObjectId) :
    (h.poison id .valueOf).invoked = (id,.valueOf) :: h.invoked ∧
    (h.poison id .toString).invoked = (id,.toString) :: (id,.valueOf) :: h.invoked := ⟨rfl,rfl⟩

theorem poison_fresh (h : State) (id : ObjectId) (method : Hook) :
    (h.poison id method).heap.node h.heap.next = some (.allocated .plain) ∧
    (h.poison id method).heap.next = h.heap.next+1 ∧
    (h.poison id method).exceptions = h.heap.next :: h.exceptions :=
  ⟨fresh_node _ _,advances _ _,rfl⟩

private def findHook (id : ObjectId) : List (ObjectId × Hook) → Option Hook
  | [] => none
  | (key,method) :: rest => if key = id then some method else findHook id rest

-- Small decimal strings use the shared StringNumericLiteral reader.
-- Unimplemented strings and object conversion paths have no plan.
private def numberPlan (h : State) : V → Option (Plan Values.Number)
  | .object id => do return .poison id (← findHook id h.hooks)
  | .symbol _ | .primitive (.big _) => some (.result (.error .typeError))
  | .primitive d => do
    if let .text s := d then
      guard (s.length ≤ 15 && s.all (fun c => 48 ≤ c && c ≤ 57))
    return .result (.ok (← ArrayScripts.primitiveNumber d))

def indexPlan (h : State) (x : V) : Option (Plan Nat) := do
  match ← numberPlan h x with
  | .poison id method => return .poison id method
  | .result (.error e) => return .result (.error e)
  | .result (.ok n) => return .result (toIndex n)

def valuePlan (h : State) (x : V) (big : Bool) : Option (Plan V) := do
  if big then
    match x with
    | .primitive (.big _) => return .result (.ok x)
    | .primitive (.flag b) => return .result (.ok (.primitive (.big (if b then 1 else 0))))
    | .object id => return .poison id (← findHook id h.hooks)
    | .primitive (.text _) => none
    | _ => return .result (.error .typeError)
  else
    match ← numberPlan h x with
    | .poison id method => return .poison id method
    | .result (.error e) => return .result (.error e)
    | .result (.ok n) => return .result (.ok (.primitive (.number n)))

theorem symbol_conversion (h : State) (id : SymbolId) :
    indexPlan h (.symbol id) = some (.result (.error .typeError)) ∧
    ∀ big, valuePlan h (.symbol id) big = some (.result (.error .typeError)) :=
  ⟨rfl,fun big => by cases big <;> rfl⟩

theorem numeric_domains (h : State) (n : Values.Number) (z : Int) :
    indexPlan h (.primitive (.number n)) = some (.result (toIndex n)) ∧
    valuePlan h (.primitive (.number n)) true = some (.result (.error .typeError)) ∧
    valuePlan h (.primitive (.big z)) false = some (.result (.error .typeError)) ∧
    valuePlan h (.primitive (.big z)) true = some (.result (.ok (.primitive (.big z)))) :=
  ⟨rfl,rfl,rfl,rfl⟩

structure Arguments where
  receiver : V
  index : Plan Nat
  value : Plan V
  little : Bool

def Arguments.conversions (a : Arguments) : Conversions State :=
  {index := a.index.run, value := fun _ => a.value.run,
   little := a.little, observe := State.observe}

def Invoke.plan (h : State) (i : Invoke) : Option Arguments := do
  let target ← h.target i.receiver
  guard (DataViewTable.slots h.heap target).isSome
  let index ← indexPlan h (← i.index.eval h)
  let value ← match i.op.write,i.value with
    | false,none => some (Plan.result (.ok Objects.Value.undef))
    | true,some arg => do valuePlan h (← arg.eval h) i.op.format.big
    | _,_ => none
  return ⟨.object target,index,value,i.little⟩

theorem ignored_value {h : State} {op : Operation} {r : V} {idx : Plan Nat}
    {a b : Plan V} {little : Bool} (readOnly : op.write = false) :
    prepare (DataViewTable.slots h.heap) r op (Arguments.mk r idx a little).conversions h =
    prepare (DataViewTable.slots h.heap) r op (Arguments.mk r idx b little).conversions h := by
  rw [prepare,prepare]
  cases DataViews.read (DataViewTable.slots h.heap) r with
  | none => rfl
  | some pair =>
    obtain ⟨obj,view⟩ := pair
    dsimp only [Arguments.conversions]
    cases idx.run h with
    | mk answer t =>
      cases answer with
      | error => rfl
      | ok i => dsimp only;rw [get_ignores_value readOnly,get_ignores_value readOnly];rfl

end JsProof.Test262.DataViewRange
