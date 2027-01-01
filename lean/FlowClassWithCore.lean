import FlowClassLinearGuard
import FlowClassLinearScope
import FlowClassCommandAfter
import FlowLinearIsolate
import Test262ProxyWithResolution

/-! Attach the reference effect to a compositional plan. A thrown signal
    carries the current world, whereas an unsupported operation has no trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code World

structure Built {A : Type} (op : Eval A) where
  code : Code (Signal A)
  compiled : ∀ s, effect code s = op.run s

variable {A B : Type} {e : Eval A}

theorem Built.trace (p : Built e) {s out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start p.code s)
      (Flow.VM.start (.done out) t) ↔ e.run s = some (out,t) := by
  rw [Flow.Linear.trace_iff,p.compiled]

def next (op : Code (Signal A)) (k : A → Code (Signal B)) : Code (Signal B) :=
  op.bind fun
  | .normal x => k x
  | .abrupt why => .done (.abrupt why)

def Built.follow {k : A → Eval B} (p : Built e) (q : ∀ a, Built (k a)) :
    Built (e >>= k) where
  code := next p.code fun a => (q a).code
  compiled s := by
    rw [next,sequence,p.compiled]
    change _ = (e.chain k).run s
    dsimp only [Eval.chain]
    cases e.run s with
    | none => rfl
    | some p =>
      obtain ⟨r,t⟩ := p
      cases r with
      | normal a => exact (q a).compiled t
      | abrupt => rfl

def result (a : A) : Built (pure a) := ⟨.done (.normal a),fun _ => rfl⟩

def refuse : Built (unsupported (α := A)) :=
  ⟨.blocked "unsupported with operation",fun _ => rfl⟩

def fault (why : Fault) : Built (throwFault (α := A) why) :=
  ⟨.done (.abrupt why),fun _ => rfl⟩

def read : Built readWorld := ⟨.read fun s => .done (.normal s),fun _ => rfl⟩

def write (t : World) : Built (writeWorld t) := ⟨.write t (.done (.normal ())),fun _ => rfl⟩

def record (ev : Event) : Built (event ev) :=
  ⟨.read fun s => .write (s.emit ev) (.done (.normal ())),fun _ => rfl⟩

def require (b : Bool) : Built (need b) := by
  cases b
  · exact refuse
  · exact result ()

def requireSome (answer : Option A) : Built (demand answer) := by
  cases answer with
  | none => exact refuse
  | some a => exact result a

def inspectAt (f : World → Option A) : Built (inspectWorld f) where
  code := .read fun s => fetch (f s) fun a => .done (.normal a)
  compiled s := by
    rw [effect,inspectWorld]
    dsimp only
    cases f s <;> rfl

end JsProof.Test262.ProxyWith.ScopeFlow
