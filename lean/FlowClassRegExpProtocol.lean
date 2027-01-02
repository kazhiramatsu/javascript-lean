import FlowClassRegExpExecute

/-! RegExpExec first reads exec. A callable value receives the original
    receiver and subject. Only null and object results are accepted.
    The branded fallback uses the heap left by the property lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternProtocol
open Objects
open Values (Text)
open ObjectEffect (Code next chain)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  conversion : Coercion.Methods S Q R
  getter : Dispatcher S Q R
  builtin : ObjectId → Text → Code S Q R (Option ObjectId)

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : RegExpExec.Ops S) :
    Prop where
  conversion : Coercion.Models sys m.conversion ops.strings.conversion
  getter : Dispatches sys m.getter ops.getter
  builtin : ∀ i s, Implements sys (m.builtin i s) (fun h => ops.builtin h i s)

variable {m : Methods S Q R} {ops : RegExpExec.Ops S}

def accept : Objects.Value → Code S Q R (Option ObjectId)
  | .primitive .null => .done (.normal none)
  | .object i => .done (.normal (some i))
  | _ => .done .typeError

theorem accept_iff (v) :
    Implements sys (accept v) (fun h => some (RegExpExec.accept v h)) := by
  rcases v with (_|_|_|_|_|_)|_|_ <;> exact Implements.done _

def dispatch (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId)
    (s : Text) (fn : Objects.Value) : Code S Q R (Option ObjectId) := .read fun h =>
  if m.conversion.callable h fn then
    next (m.conversion.call fn (.object i) [.primitive (.text s)]) accept
  else if ops.branded h i then m.builtin i s
  else .done .typeError

theorem dispatch_iff (ok : Models sys m ops) (i s fn) :
    Implements sys (dispatch m ops i s fn) (RegExpExec.dispatch ops i s fn) := by
  intro h result t
  rw [dispatch,Runs.read_iff,RegExpExec.dispatch,ok.conversion.callable]
  cases ops.strings.conversion.callable h fn
  · cases ops.branded h i
    · exact Implements.done _
    exact ok.builtin i s
  exact chain (ok.conversion.call fn (.object i) [.primitive (.text s)])
    (g := fun v h => some (RegExpExec.accept v h)) accept_iff

def run (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId) (s : Text) :=
  next (OrdinaryAccess.get m.getter i RegExpExec.execKey (.object i) ops.fuel)
    (dispatch m ops i s)

theorem run_iff (ok : Models sys m ops) (i s) :
    Implements sys (run m ops i s) (fun h => RegExpExec.run ops h i s) :=
  chain (OrdinaryAccess.get_iff ok.getter i RegExpExec.execKey (.object i) ops.fuel)
    (dispatch_iff ok i s)

theorem executes (ok : Models sys m ops) {h i s answer t} :
    Runs sys (run m ops i s) h answer t ↔ RegExpExec.Executes ops h i s (answer,t) :=
  (run_iff ok i s).trans RegExpExec.run_iff

def test (m : Methods S Q R) (ops : RegExpExec.Ops S) (i : ObjectId) (v : Objects.Value) :=
  next (PatternActions.text m.conversion ops.strings v) fun s =>
    next (run m ops i s) fun result => .done (.normal result.isSome)

theorem test_iff (ok : Models sys m ops) (i v) :
    Implements sys (test m ops i v) (fun h => RegExpUnit.test ops h (.object i) v) :=
  chain (PatternActions.text_iff (ops := ops.strings) ok.conversion v)
    (g := fun s t => Outcome.after (RegExpExec.run ops t i s)
      fun answer u => some (Objects.Completion.normal answer.isSome,u))
    (fun s => chain (run_iff ok i s)
      (g := fun answer u => some (Objects.Completion.normal answer.isSome,u))
      (fun _ => Implements.done _))

end JsProof.Flow.PatternProtocol
