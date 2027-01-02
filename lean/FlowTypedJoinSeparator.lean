import FlowTypedJoinHooks
import Test262TypedJoin

/-! A disabled toString allows valueOf. The throwing conversion
records its call and allocates the distinct error before returning. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinComposition
open TypedJoin
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text}
open TypedWindow (Memory Event emit)
open GeneratorMeta (str)
variable {d : Separator} {h t : Memory}

def response (self : V) : Nat → Separator → Code Memory (Objects.Completion V)
  | 1,_ => .done (.normal self)
  | 2,_ => .done (.normal (str "[object Object]"))
  | 4,.own s | 5,.fallback s => .done (.normal (.primitive (.text s)))
  | 6,.throwing => .read fun h =>
    let (i,u) := h.allocate {prototype:=some 8}
    .write u (.done (.throwValue (.object i)))
  | _,_ => .done .typeError

def dispatch (d : Separator) : Dispatcher (List Event) Empty Empty :=
  fun fn self args => .read fun s => .write (emit s fn self args)
    (if args = [] ∧ self = .object idArg then response self fn d else .done .typeError)

theorem dispatches (d : Separator) : Dispatches machine (dispatch d) (call d) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff]
  unfold dispatch call
  dsimp only
  by_cases hit : args = [] ∧ self = .object idArg
  · rw [ite_eq_left hit,ite_eq_left hit]
    rcases fn with _|_|_|_|_|_|_|_ <;> cases d <;> rfl
  · rw [ite_eq_right hit,ite_eq_right hit]
    rfl

def callable (v : V) :=
  decide (v = .object 1 ∨ v = .object 2 ∨ v = .object 4 ∨ v = .object 5 ∨ v = .object 6)

def usingSeparator (a : Snapshot) (d : Separator) :=
  schedule (dispatch d) callable (call d) a

theorem models_separator (a : Snapshot) (d : Separator) :
    Flow.JoinSchedule.Models machine (usingSeparator a d) (ops (convert d) a) :=
  models (dispatches d) callable a

def separate (a : Snapshot) (d : Separator) :=
  Flow.JoinSchedule.separator (usingSeparator a d) (argument d)

theorem separate_iff :
    Trace (separate a d) (initial d) out t ↔ delimiter d = some (out,t) := by
  rw [separate,Trace,Flow.VM.execution_iff,Flow.JoinSchedule.separator_iff (models_separator a d)]
  cases d with
  | primitive x => cases x <;> rfl
  | _ => rfl

def execute (a : Snapshot) (d : Separator) :=
  Flow.TypedJoining.invoke (usingSeparator a d) a.record (argument d)

theorem execute_iff :
    Trace (execute a d) (initial d) out t ↔ Executed a d (out,t) :=
  Flow.TypedJoining.trace (models_separator a d)

end JsProof.Test262.TypedJoinComposition
