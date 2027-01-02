import FlowClassStringPlan
import FlowClassOrdinarySet
import ObjectRegExpInputRules

/-! Constructor initialization for unbranded patterns. Conversion
    may replace the heap or throw. Syntactic rejection allocates an
    error, while a pattern outside the accepted grammar blocks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternConstruction
open Objects
open RegExpConstructor (Ops raw zero ready protoKey)
open RegExpMatchAll (Matcher)
open Values (Text)
open ObjectEffect (Code next chain)
open Linear (machine effect sequence effect_of_implements)
open Effect (Implements)
variable {S : Type}

structure Methods (S : Type) where
  strings : StringPlan.Methods S
  getter : OrdinaryAccess.Dispatcher S Empty Empty
  setter : OrdinaryAccess.Dispatcher S Empty Empty

structure Models (m : Methods S) (ops : Ops S) : Prop where
  strings : StringPlan.Models m.strings ops.strings
  getter : OrdinaryAccess.Dispatches machine m.getter ops.getter
  setter : OrdinaryAccess.Dispatches machine m.setter ops.setter

variable {m : Methods S} {ops : Ops S}

def convert (m : Methods S) (ops : Ops S) (v : Objects.Value) : Code S Empty Empty Text :=
  if v = .undef then .done (.normal [])
  else PatternActions.text m.strings.conversion ops.strings v

theorem convert_iff (ok : Models m ops) (v) :
    Implements machine (convert m ops v) (fun h => RegExpConstructor.convert ops h v) := by
  intro h out t
  dsimp only [convert,RegExpConstructor.convert]
  by_cases missing : v = .undef
  · rw [ite_eq_left missing,ite_eq_left missing]
    exact Implements.done _
  rw [ite_eq_right missing,ite_eq_right missing]
  exact PatternActions.text_iff (ops := ops.strings) ok.strings.convert _

def write (m : Methods S) (ops : Ops S) (i : ObjectId) (s f : Text) :
    Code S Empty Empty Matcher :=
  if ops.accepts s f then
    next (OrdinaryAccess.set m.setter i RegExpExec.lastKey zero (.object i) ops.fuel)
      fun b => .done (if b then .normal (ready i s f) else .typeError)
  else .blocked "unrecognized pattern or flags"

theorem write_iff (ok : Models m ops) (i s f) :
    Implements machine (write m ops i s f) (RegExpConstructor.write ops i s f) := by
  intro h out t
  rw [write,RegExpConstructor.write]
  cases ops.accepts s f
  · exact Implements.blocked _
  refine chain (OrdinaryAccess.set_iff ok.setter i RegExpExec.lastKey zero (.object i) ops.fuel)
    (k := fun b => .done (if b then .normal (ready i s f) else .typeError))
    (g := fun b u => some (if b then (.normal (ready i s f),u) else (.typeError,u))) ?_
  intro b
  cases b <;> exact Implements.done _

def finish (m : Methods S) (ops : Ops S) (proto i : ObjectId) (s f : Text) :
    Code S Empty Empty Matcher :=
  match RegExpFault.diagnose s f with
  | some _ => .read fun h =>
    let (j,t) := h.allocate (RegExpFault.fault proto)
    .write t (.done (.throwValue (.object j)))
  | none => write m ops i s f

theorem finish_iff (ok : Models m ops) (proto i s f) :
    Implements machine (finish m ops proto i s f) (RegExpInputs.finish ops proto i s f) := by
  intro h out t
  rw [finish,RegExpInputs.finish]
  cases RegExpFault.diagnose s f with
  | none => exact write_iff ok i s f
  | some =>
    rw [Linear.runs_iff]
    rfl

def setup (m : Methods S) (ops : Ops S) (proto i : ObjectId) (p f : Objects.Value) :
    Code S Empty Empty Matcher :=
  next (convert m ops p) fun s => next (convert m ops f) (finish m ops proto i s)

theorem initialized (ok : Models m ops) (proto i p f) :
    Implements machine (setup m ops proto i p f) (RegExpInputs.init ops proto i p f) :=
  chain (convert_iff ok p) fun s => chain (convert_iff ok f) (finish_iff ok proto i s)

end JsProof.Flow.PatternConstruction
