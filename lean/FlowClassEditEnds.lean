import FlowClassEditPrepare

/-! LengthOfArrayLike and the initial pop/shift Get precede the mutation
    schedule. Even an empty pop schedules a numeric length write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EditSchedule
open Objects
open Objects.ArrayEdit (Action Ops)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.ArrayEnds (Method)

def insert (i n k : Nat) (items : List Objects.Value) : Code S Q R ArrayEnds.Plan :=
  if n+items.length > ArraySearch.limit then .done .typeError
  else .done (.normal (ArrayEnds.insert i n k items))

theorem insert_iff (i n k items) :
    Implements sys (insert i n k items) (fun h => ArrayEnds.add h i n k items) := by
  intro h a t
  dsimp only [insert,ArrayEnds.add]
  by_cases full : n+items.length > ArraySearch.limit
  · rw [ite_eq_left full,ite_eq_left full]
    exact Implements.done (Objects.Completion.typeError (A := ArrayEnds.Plan))
  rw [ite_eq_right full,ite_eq_right full]
  exact Implements.done (Objects.Completion.normal _)

def take (m : Methods S Q R) (i n k : Nat) : Code S Q R ArrayEnds.Plan :=
  Coercion.transform (m.base.get i (Assign.indexKey k))
    (Outcome.map (ArrayEnds.remove i n k))

theorem take_iff (ok : Models sys m ops) (i n k) :
    Implements sys (take m i n k) (fun h => ArrayEnds.take ops h i n k) :=
  ObjectEffect.map (ok.base.get i _) (Outcome.map (ArrayEnds.remove i n k))

def choose (m : Methods S Q R) (i : ObjectId) (args : List Objects.Value) :
    Method → Nat → Code S Q R ArrayEnds.Plan
  | .push,n => insert i n n args
  | .unshift,n => insert i n 0 args
  | .pop,0 | .shift,0 => .done (.normal (ArrayEnds.empty i))
  | .pop,n+1 => take m i n n
  | .shift,n+1 => take m i n 0

theorem choose_iff (ok : Models sys m ops) (i args kind n) :
    Implements sys (choose m i args kind n) (fun h => ArrayEnds.choose ops h i args kind n) := by
  cases kind with
  | push => exact insert_iff i n n args
  | unshift => exact insert_iff i n 0 args
  | pop | shift =>
    cases n with
    | zero => exact Implements.done (Objects.Completion.normal (ArrayEnds.empty i))
    | succ n => exact take_iff ok i n _

def ends (m : Methods S Q R) (kind : Method) (receiver : Objects.Value) (args : List Objects.Value) :
    Code S Q R ArrayEnds.Plan :=
  next (IndexSearch.boxed m.base receiver) fun i =>
  next (measure m i) fun len =>
    choose m i args kind (ArraySearch.toLength len)

theorem ends_iff (ok : Models sys m ops) (kind receiver args) :
    Implements sys (ends m kind receiver args)
      (fun h => ArrayEnds.prepare ops h kind receiver args) :=
  chain (IndexSearch.boxed_iff ok.base receiver) fun i =>
  chain (measure_iff ok i) fun len =>
    choose_iff ok i args kind (ArraySearch.toLength len)

end JsProof.Flow.EditSchedule
