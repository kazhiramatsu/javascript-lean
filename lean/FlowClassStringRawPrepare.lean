import FlowClassJoinRun
import ObjectStringRaw

/-! Coerce the template, read and coerce its raw property, then capture the raw object's length once. A literal piece is always converted, even for null or undefined. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RawSchedule
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open JoinSchedule (Methods Models measure measure_iff add)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {m : Methods S Q R} {ops : StringRaw.Ops S}

def prepare (m : Methods S Q R) (template : Objects.Value) : Code S Q R StringRaw.Plan :=
  next (IndexSearch.boxed m.base template) fun cooked =>
  next (m.base.get cooked StringRaw.rawKey) fun raw =>
  next (IndexSearch.boxed m.base raw) fun source =>
  next (measure m source) fun count => .done (.normal ⟨source,count⟩)

theorem prepare_iff (ok : Models sys m ops) (template) :
    Implements sys (prepare m template) (fun h => StringRaw.prepare ops h template) :=
  chain (IndexSearch.boxed_iff ok.base template) fun cooked =>
  chain (ok.base.get cooked StringRaw.rawKey) fun raw =>
  chain (IndexSearch.boxed_iff ok.base raw) fun source =>
  chain (measure_iff ok source) fun count => Implements.done (Objects.Completion.normal (StringRaw.Plan.mk source count))

def append (m : Methods S Q R) (v : Objects.Value) (a : Text) : Code S Q R Text :=
  next (m.text v) (add a)

theorem append_iff (ok : Models sys m ops) (v a) :
    Implements sys (append m v a) (fun h => StringRaw.addText ops h v a) := by
  apply chain (ok.text v)
  intro s h out t
  dsimp only
  rw [add]
  cases ArrayJoin.append a s with
  | none => exact Implements.blocked _
  | some b => exact Implements.done _

def piece (m : Methods S Q R) (i k : Nat) (a : Text) : Code S Q R Text :=
  next (m.base.get i (Assign.indexKey k)) fun v => append m v a

theorem piece_iff (ok : Models sys m ops) (i k a) :
    Implements sys (piece m i k a) (fun h => StringRaw.piece ops h i k a) :=
  chain (ok.base.get i (Assign.indexKey k)) fun v => append_iff ok v a

def gap (m : Methods S Q R) (n : Nat) (args : List Objects.Value) (b : Text) : Code S Q R Text :=
  match n,args with
  | 0,_ | _,[] => .done (.normal b)
  | _+1,x::_ => append m x b

theorem gap_iff (ok : Models sys m ops) (n args b) :
    Implements sys (gap m n args b) (fun h => StringRaw.substitution ops h n args b) := by
  cases n with
  | zero => exact Implements.done _
  | succ n =>
    cases args with
    | nil => exact Implements.done _
    | cons x _ => exact append_iff ok x b

def advance (m : Methods S Q R) (i k n : Nat) (args : List Objects.Value) (a : Text) :=
  next (piece m i k a) (gap m n args)

theorem advance_iff (ok : Models sys m ops) (i k n args a) :
    Implements sys (advance m i k n args a) (fun h => StringRaw.advance ops h i k n args a) :=
  chain (piece_iff ok i k a) (gap_iff ok n args)

end JsProof.Flow.RawSchedule
