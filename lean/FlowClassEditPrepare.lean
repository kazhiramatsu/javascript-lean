import FlowClassEditMethods

/-! Conversion precedes species allocation. Computing the edit schedule
    neither re-reads length nor converts an omitted second argument. -/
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

open Objects.ArraySearch (Offset toLength)
open Objects.ArrayEdit (Request)

def measure (m : Methods S Q R) (i : ObjectId) : Code S Q R Offset :=
  next (m.base.get i Assign.lengthKey) m.base.convert

theorem measure_iff (ok : Models sys m ops) (i) :
    Implements sys (measure m i) (fun h => ArrayEdit.measure ops h i) :=
  chain (ok.base.get i Assign.lengthKey) (fun v => ok.base.convert v)

def second (m : Methods S Q R) (r : Request) : Code S Q R Offset :=
  match r.second with
  | none => .done (.normal (.natural 0))
  | some v => m.base.convert v

theorem second_iff (ok : Models sys m ops) (r) :
    Implements sys (second m r) (fun h => ArrayEdit.remaining ops h r) := by
  intro h out t
  dsimp only
  rw [second,ArrayEdit.remaining]
  cases r.second with
  | none => exact Implements.done (Objects.Completion.normal (Offset.natural 0))
  | some v => exact ok.base.convert v

def allocate (m : Methods S Q R) (r : Request) (i len : Nat) (x y : Offset) :
    Code S Q R ArrayEdit.Plan :=
  let count := r.count len (ArrayEdit.relative len x) y
  if len-count+r.items.length > ArraySearch.limit then .done .typeError
  else Coercion.transform (m.allocate i count)
    (Outcome.map fun target => r.plan i target len x y)

theorem allocate_iff (ok : Models sys m ops) (r i len x y) :
    Implements sys (allocate m r i len x y) (fun h => ArrayEdit.allocate ops h r i len x y) := by
  intro h out t
  dsimp only [allocate,ArrayEdit.allocate]
  by_cases full : len-r.count len (ArrayEdit.relative len x) y+r.items.length > ArraySearch.limit
  · rw [ite_eq_left full,ite_eq_left full]
    exact Implements.done (Objects.Completion.typeError (A := ArrayEdit.Plan))
  rw [ite_eq_right full,ite_eq_right full]
  exact ObjectEffect.map (ok.allocate i _) (Outcome.map fun target => r.plan i target len x y)

def cut (m : Methods S Q R) (r : Request) : Code S Q R ArrayEdit.Plan :=
  next (IndexSearch.boxed m.base r.receiver) fun i =>
  next (measure m i) fun len =>
  next (m.base.convert r.start) fun x =>
  next (second m r) fun y =>
    allocate m r i (toLength len) x y

theorem cut_iff (ok : Models sys m ops) (r) :
    Implements sys (cut m r) (fun h => ArrayEdit.prepare ops h r) :=
  chain (IndexSearch.boxed_iff ok.base r.receiver) fun i =>
  chain (measure_iff ok i) fun len =>
  chain (ok.base.convert r.start) fun x =>
  chain (second_iff ok r) fun y =>
    allocate_iff ok r i (toLength len) x y

end JsProof.Flow.EditSchedule
