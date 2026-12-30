import Test262ErmClosedRead
import Test262ErmClosedRun

/-!
Async disposal, move, registration and capture of an outer array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmOrder
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)

/-- A method is invoked on the original resource. The unused numeric
    field belongs to the original literal and survives registration. -/
structure Method where
  value : Nat
  pushed : Nat
  deriving Repr, Lean.ToExpr

def Method.bind (m : Method) (name : String) : ResourceEffect.Op :=
  let code : ResourceEffect.Code := ⟨false,.push (.literal (num m.pushed)) none⟩
  .variableDef name (.init (.fresh ⟨some ("value",num m.value),[.method .async code]⟩))

inductive Action where
  | one (m : Method)
  | around (expression : Bool) (first : Nat) (m : Method) (last : Nat)
  | twice (move expected : Bool) (x y : Method)
  deriving Repr, Lean.ToExpr

structure Program where
  action : Action
  expected : List Nat
  deriving Repr, Lean.ToExpr

def Action.names : Action → List String
  | .twice moved .. => ["disposed","stack","firstDisposable","secondDisposable"] ++
      (if moved then ["newStack"] else [])
  | _ => ["disposed","stack","disposable"]

def Action.receiver : Action → String
  | .twice true .. => "newStack"
  | _ => "stack"

def add (expression : Bool) (n : Nat) : ResourceEffect.Op :=
  if expression then
    .add "stack" "defer" [.closure ⟨false,.push (.literal (num n)) none⟩]
  else
    .add "stack" "adopt" [.literal (num n),.closure ⟨false,.push .parameter none⟩]

def Action.ops (a : Action) : List ResourceEffect.Op :=
  ErmLocal.stack .async :: match a with
    | .one m => [m.bind "disposable",ErmLocal.useName "disposable"]
    | .around expr n m z =>
      [add expr n,m.bind "disposable",ErmLocal.useName "disposable",add expr z]
    | .twice move _ x y =>
      [x.bind "firstDisposable",y.bind "secondDisposable",ErmLocal.useName "firstDisposable",
       ErmLocal.useName "secondDisposable"] ++
        (if move then [.variableDef "newStack" (.move "stack")] else [])

/-- Two nested async functions. The outer log is captured by the same
    lexical reference in every registration. The admitted inner names
    are disjoint from the outer log name. -/
def root := promise {world := ResourceEffect.realm .async}

def setup (a : Action) : Option Frame := do
  let f ← ErmLocal.runLocal .async a.names [.variableDef "disposed" .array] root.2.world
  let (body,t) := promise {world := f.heap}
  guard (body = 1)
  ResourceEffect.run a.ops {f with heap := t.world}

theorem established {a f} (ok : setup a = some f) :
    ∃ init g q, ErmLocal.frame .async a.names root.2.world = some init ∧
      ResourceEffect.Trace [.variableDef "disposed" .array] init g ∧
      promise {world := g.heap} = (1,q) ∧
      ResourceEffect.Trace a.ops {g with heap := q.world} f := by
  obtain ⟨g,alloc,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,id,work⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨i,fr,effect⟩ := ErmLocal.local_trace alloc
  exact ⟨i,g,_,fr,effect,Prod.ext (gate.mp id) rfl,ResourceEffect.executed work⟩

def Program.expectedLog (p : Program) : List ResourceEffect.Source :=
  p.expected.map fun n => .constant (num n)

def Action.schedule : Action → List Task
  | .one _ => [.dispose 2,.complete 1,.complete 0,.observe]
  | .around .. => [.dispose 2,.dispose 2,.dispose 2,.complete 1,.complete 0,.observe]
  | .twice true .. => [.dispose 2,.dispose 2,.relay 1,.complete 1,.complete 0,.observe]
  | .twice false .. => [.dispose 2,.complete 0,.dispose 2,.observe]

end JsProof.Test262.ErmOrder
