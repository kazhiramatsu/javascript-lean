import FlowClassRegExpLineScan

/-! Permission precedes scanning. A denied host gate and an unhandled
    source cannot masquerade as an exception in the evaluated script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.RegExpLine
open Objects
open Objects.RegExpLine
open Values (Text)
open Linear (effect sequence machine emit insist)
variable {W S : Type}

def inspect (allow : Text → Bool) (s : Text) : Linear.Code W Gate :=
  if allow s then (recognize s).bind fun
    | some (m,c) => .done (.rejected m c)
    | none => .done .unknown
  else .done .denied

theorem inspect_effect (allow s) (w : W) :
    effect (inspect allow s) w = some (permission allow s,w) := by
  rw [inspect,permission]
  cases allow s
  · rfl
  rw [ite_eq_left rfl,sequence,recognize_effect]
  cases classify s with
  | none => rfl
  | some pair => cases pair; rfl

def raise (proto : ObjectId) : Linear.Code (Heap S) (Objects.Completion Objects.Value) :=
  (emit fun h => h.allocate (RegExpFault.fault proto)).bind fun i =>
    .done (.throwValue (.object i))

def execute (allow : Text → Bool) (s : Text) (proto : ObjectId) :
    Linear.Code (Heap S) (Objects.Completion Objects.Value) :=
  (inspect allow s).bind fun
    | .denied => .blocked "dynamic compilation was not permitted"
    | .unknown => .blocked "outside the line-rejection fragment"
    | .rejected .. => raise proto

theorem execute_effect (allow s proto) (h : Heap S) :
    effect (execute allow s proto) h = evaluate allow s proto h := by
  rw [execute,sequence,inspect_effect,evaluate]
  cases permission allow s <;> rfl

theorem raised_iff {allow s proto i t} {h : Heap S} :
    Runs machine (execute allow s proto) h (.throwValue (.object i)) t ↔
      Raised allow s proto h i t := by
  rw [Linear.runs_iff,execute_effect,evaluate_iff]

theorem blocked {allow : Text → Bool} {s} (no : allow s = false) (proto) (h : Heap S) :
    effect (execute allow s proto) h = none := by
  rw [execute_effect,evaluate,permission,no]
  rfl

end JsProof.Flow.RegExpLine
