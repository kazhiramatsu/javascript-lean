import FlowClassIntegrityMethods

/-! Seal issues a Define directly. Freeze and both tests re-read each
    descriptor in the current heap and can skip a vanished property.
    Exceptions and negative checks stop the walk in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Integrity
open Objects (Heap ObjectId Key Descriptor)
open Objects.Properties (Fields)
open Objects.Integrity (Ops Task)
open ObjectEffect (next Code lift chain atomic)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def visit (m : Methods S Q R) (i : ObjectId) (k : Key) : Task → Code S Q R Bool
  | .set .sealed => changeKey m i k Objects.Integrity.fixed
  | .set .frozen => next (m.own i k) fun
    | none => .done (.normal true)
    | some d => changeKey m i k (Objects.Integrity.patch .frozen d)
  | .check level => next (m.own i k) fun
    | none => .done (.normal true)
    | some d => .done (.normal (Objects.Integrity.passes level d))

theorem visit_iff (ok : Models sys m ops) (i k task) :
    Implements sys (visit m i k task) (fun h => Objects.Integrity.visit ops h i k task) := by
  cases task with
  | set level =>
    cases level with
    | sealed => exact change_iff ok ..
    | frozen =>
      simp only [visit,Objects.Integrity.visit,Objects.Integrity.after]
      apply chain (ok.own i k)
      intro d
      cases d with
      | none => exact Implements.done _
      | some d => exact change_iff ok ..
  | check level =>
    simp only [visit,Objects.Integrity.visit,Objects.Integrity.after]
    apply chain (ok.own i k)
    intro d
    cases d <;> exact Implements.done _

def walk (m : Methods S Q R) (i : ObjectId) (task : Task) : List Key → Code S Q R Bool
  | [] => .done (.normal true)
  | k::rest => next (visit m i k task) fun ok =>
    if ok then walk m i task rest else .done (.normal false)

theorem walk_iff (ok : Models sys m ops) (i task ks) :
    Implements sys (walk m i task ks) (fun h => Objects.Integrity.walk ops i task h ks) := by
  induction ks with
  | nil => exact Implements.done _
  | cons k rest ih =>
    simp only [walk,Objects.Integrity.walk,Objects.Integrity.after]
    apply chain (visit_iff ok i k task)
    intro b
    cases b
    · exact Implements.done _
    · exact ih

def run (m : Methods S Q R) (i : ObjectId) (task : Task) : Code S Q R Bool :=
  next (start m i task) fun ready =>
    if ready then next (m.keys i) (walk m i task)
    else .done (.normal false)

theorem run_iff (ok : Models sys m ops) (i task) :
    Implements sys (run m i task) (fun h => Objects.Integrity.run ops h i task) := by
  unfold run Objects.Integrity.run Objects.Integrity.after
  apply chain (start_iff ok i task)
  intro b
  cases b
  · exact Implements.done _
  · exact chain (ok.keys i) (walk_iff ok i task)

def operate (m : Methods S Q R) (v : Objects.Value) (task : Task) : Code S Q R Objects.Value :=
  match v with
  | .object i => next (run m i task) fun b =>
    match task with
    | .set _ => .done (if b then .normal v else .typeError)
    | .check _ => .done (.normal (.primitive (.flag b)))
  | _ => match task with
    | .set _ => .done (.normal v)
    | .check _ => .done (.normal (.primitive (.flag true)))

theorem operate_iff (ok : Models sys m ops) (v task) :
    Implements sys (operate m v task) (fun h => Objects.Integrity.apply ops h v task) := by
  cases v with
  | object i =>
    simp only [operate,Objects.Integrity.apply,Objects.Integrity.after]
    apply chain (run_iff ok i task)
    intro b
    cases task <;> cases b <;> exact Implements.done _
  | _ => cases task <;> exact Implements.done _

end JsProof.Flow.Integrity
