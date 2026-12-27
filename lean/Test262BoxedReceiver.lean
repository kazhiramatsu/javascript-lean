import Test262BoxedRealm

/-! The boxed value is determined before a method is looked up.
A new Date has [[DateValue]], distinct from all three data slots.
Its exact clock reading is never inspected by an unrelated method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.BoxedBrand
open Objects
open Values (Datum Text Number)

inductive Input where
  | primitive (value : Datum)
  | emptyObject
  deriving Repr, Lean.ToExpr

def Input.truth : Input → Bool
  | .primitive d => d.truth
  | .emptyObject => true

inductive Receiver where
  | boolean (input : Input)
  | number (value : Number)
  | string (units : Text)
  | ordinary
  | literal (x : Datum)
  | date (epoch : Bool)
  deriving Repr, Lean.ToExpr

def Receiver.payload : Receiver → Option Datum
  | .boolean x => some (.flag x.truth)
  | .number n => some (.number n)
  | .string u => some (.text u)
  | _ => none

def Receiver.proto : Receiver → ObjectId
  | .boolean _ => Family.boolean.proto
  | .number _ => Family.number.proto
  | .string _ => Family.string.proto
  | .date _ => 5
  | _ => 0

def Receiver.entries : Receiver → List (Key × Descriptor)
  | .literal d => [(PrimitiveHome.key "x",.fresh (.primitive d))]
  | .string units =>
    Assign.stringEntries 0 units ++
      [(Assign.lengthKey,.data (.primitive (.number (Number.ofNat units.length))) false false false)]
  | _ => []

def Receiver.node (r : Receiver) : Object :=
  {prototype := some r.proto, properties := r.entries}

def Receiver.valid : Receiver → Bool
  | .string us => decide (us.length ≤ 4294967295 ∧ us.all (fun u => u < 65536))
  | _ => true

def freshId : ObjectId := 21

def Receiver.state (r : Receiver) (now : Number) : State :=
  let slots := match r.payload with
    | none => baseSlots
    | some d => (freshId,d) :: baseSlots
  let date := match r with
    | .date epoch => some (if epoch then .posZero else now)
    | _ => none
  ⟨slots,date⟩

def Receiver.heap (r : Receiver) (now : Number) : World :=
  ⟨nodes ++ [r.node],r.state now⟩

theorem cell (r : Receiver) (now : Number) : (r.heap now).node freshId = some r.node := rfl

theorem fresh (r : Receiver) (now : Number) : initial.node freshId = none ∧
    (r.heap now).nodes = (initial.allocate r.node).2.nodes := ⟨rfl,rfl⟩

theorem keeps (r : Receiver) (now : Number) (old : initial.node i = some o) :
    (r.heap now).node i = some o := Heap.allocate_preserves old _

theorem payload (r : Receiver) (now : Number) : slot (r.heap now).extra.slots freshId = r.payload := by
  cases r <;> rfl

theorem clock_free (r : Receiver) (a b : Number) :
    (r.heap a).extra.slots = (r.heap b).extra.slots := rfl

def boxProto : Objects.Value → Option ObjectId
  | .primitive (.flag _) => some Family.boolean.proto
  | .primitive (.number _) => some Family.number.proto
  | .primitive (.text _) => some Family.string.proto
  | _ => none

def boxing : Boxing.Realm State :=
  ⟨0,boxProto,fun s i v => match v with
    | .primitive d => {s with slots := (i,d) :: s.slots}
    | _ => s⟩

theorem empty_input :
    Boxing.Executes boxing initial .construct .undef (Boxing.allocated initial 0) ∧
    Input.emptyObject.truth = true := ⟨.new rfl,rfl⟩

theorem boxed {r : Receiver} (valid : r.valid = true) (stored : r.payload = some d) (now : Number) :
    Boxing.Executes boxing initial .call (.primitive d)
      ⟨.normal freshId,r.heap now,[.box (.primitive d) (.normal freshId)]⟩ := by
  apply Boxing.run_iff.mp
  cases r with
  | boolean | number => cases stored;rfl
  | string us =>
    cases stored
    change decide (us.length ≤ 4294967295 ∧ us.all (fun u => u < 65536)) = true at valid
    have yes := of_decide_eq_true valid
    have wrapped : Assign.wrapper boxProto (.primitive (.text us)) = some (Receiver.string us).node := by
      rw [Assign.wrapper,ite_eq_left yes];rfl
    have concrete : Assign.freshBox boxProto boxing.remember initial (.primitive (.text us)) =
        some (.normal freshId,(Receiver.string us).heap now) := by
      rw [Assign.freshBox,wrapped];rfl
    exact Assign.Executes.run (.next (r:=.box (.primitive (.text us))) (k:=.done)
      (t:=⟨.normal freshId,(Receiver.string us).heap now,[]⟩)
      (x:=freshId) (h':=(Receiver.string us).heap now) concrete .done)
  | _ => cases stored

theorem date_rejects (epoch : Bool) (m : Method) (args : List Objects.Value) (now : Number) :
    invoke m ((Receiver.date epoch).heap now).extra.slots (.object freshId) args = .typeError :=
  absent (payload (.date epoch) now) m args

end JsProof.Test262.BoxedBrand
