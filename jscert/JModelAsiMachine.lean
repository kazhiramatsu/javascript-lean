import JModelRequestLayer
import Test262AsiReport

/-!
Every return to a loop head uses a machine request, including the
first iteration of do-while. Each request carries the label, last
nonempty value and body of that specific loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiMachine
open Test262 Test262.Asi
open Values (Datum)
open Flow (Plan)

structure Body where
  name : Option String
  condition : Option Asi.Expr
  increment : Option Asi.Expr
  stmt : Asi.Stmt

structure Head where
  code : Body
  before : Bool
  previous : Datum

abbrev Task := Plan Asi.Scope Head Asi.Completion

def Body.instance (g : Body) (fn : Asi.Action) : Asi.Loop :=
  ⟨g.name,g.condition,g.increment,fn⟩

def Body.enter (g : Body) (before : Bool) (value : Datum) : Task Asi.Completion :=
  .send ⟨g,before,value⟩

def eval {A : Type} (op : Asi.Eval A) : Task A :=
  .action op "unsupported statement effect"

def sequence (left right : Task Asi.Completion) : Task Asi.Completion :=
  left.bind fun c =>
    if c.exit ≠ .normal then .done c
    else right.bind fun d => .done (d.fill c.value)

def choose (test : Asi.Expr) (yes no : Task Asi.Completion) : Task Asi.Completion :=
  (eval test.eval).bind fun v =>
    (if v.truth then yes else no).bind fun d => .done (d.fill (some .undef))

def compile : Asi.Stmt → Task Asi.Completion
  | .sequence a b => sequence (compile a) (compile b)
  | .choose cond yes no => choose cond (compile yes) (compile no)
  | .loop name h stmt =>
    (eval h.start.eval).bind fun _ =>
      Body.enter ⟨name,h.test,h.next,stmt⟩ true .undef
  | .after stmt cond _ => Body.enter ⟨none,some cond,none,stmt⟩ false .undef
  | p => eval (Asi.leaf p)

def test (q : Head) : Asi.Eval Bool := fun s =>
  if q.before then Asi.test q.code.condition s else some (true,s)

def resume (g : Body) : Asi.Turn → Task Asi.Completion
  | .done c => .done c
  | .more v => g.enter true v

def turn (q : Head) : Task Asi.Turn :=
  (eval (test q)).bind fun go =>
    if !go then .done (.done (Asi.normal q.previous))
    else (compile q.code.stmt).bind fun c =>
      eval (Asi.advance q.code.name q.code.increment q.previous c)

def expand (q : Head) : Task Asi.Completion := (turn q).bind (resume q.code)
def machine := Flow.plain expand

abbrev Trace (p : Task Asi.Completion) (s : Asi.Scope) (c : Asi.Completion) (t : Asi.Scope) :=
  Flow.VM.Trace expand (Flow.VM.start p s) (Flow.VM.start (.done c) t)

variable {s t u : Asi.Scope} {p : Asi.Stmt} {c : Asi.Completion}
  {g : Body} {v : Datum} {b : Bool} {q : Head}

theorem trace_iff : Trace (compile p) s c t ↔ Flow.Runs machine (compile p) s c t :=
  Flow.VM.execution_iff

theorem atom {A : Type} {a : A} {op : Asi.Eval A} :
    Flow.Runs machine (eval op) s a t ↔ op s = some (a,t) :=
  Flow.Runs.action_iff

theorem request {g : Body} :
    Flow.Runs machine (g.enter b v) s c t ↔
    Flow.Runs machine (expand ⟨g,b,v⟩) s c t :=
  Flow.Runs.send_iff.trans (and_iff_right trivial)

end JsProof.JSCert.Registered.AsiMachine
