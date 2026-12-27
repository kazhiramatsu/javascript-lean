import Test262AsyncYieldMethodBegin

/-!
The actual checks read emitted result records and getter counts. The array example directly calls $DONE() with no arguments. The other scripts call it through a downstream Promise with exactly one argument, even on normal completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open GeneratorMeta (V num flag)

def gets (tr : List Event) (e : Event) : V :=
  num (tr.filter (fun event => decide (event = e))).length

def one : List Reply → Option V
  | [.item value _] => some value
  | _ => none

def two : List Reply → Option (V × Bool)
  | [.item _ false,.item value done] => some (value,done)
  | _ => none

def seen (f : Form) (s : State) (r : Async.Outcome) : Option (List V) := do
  match f,r with
  | .rawPromise,.fulfilled v | .caught .next,.fulfilled v =>
    guard (v.same (packet 0))
    pure [← one s.replies]
  | .caught _,.fulfilled v =>
    guard (v.same (packet 1))
    let (value,_) ← two s.replies
    pure [value]
  | .nullReturn,.fulfilled v | .missingReturn,.fulfilled v =>
    guard (v.same (packet 1))
    let (value,done) ← two s.replies
    let count := if f = .nullReturn then [gets s.heap.extra .getReturn] else []
    pure ([value,flag done] ++ count)
  | .nullThrow,.rejected (.object 5) =>
    let (ctor,_) ← constructor s.heap
    pure [ctor,gets s.heap.extra .getThrow,gets s.heap.extra .getReturn]
  | _,_ => none

/-- A mismatch throws in the observer and rejects its derived promise.
Promise forwarding therefore propagates the same error to $DONE. -/
def observe (p : Program) (s : State) (slot : Nat) (r : Async.Outcome) : Batch := do
  let values ← seen p.form s r
  let out := if values = p.expected then unit else .rejected (.testError 0)
  return ({s with compared := some values},[.settle slot out])

def report (s : State) (slot : Nat) (args : List Async.Value) : Batch :=
  some ({s with reports := s.reports ++ [args]},[.settle slot unit])

def dispatch (p : Program) (fresh : Nat) (s : State) : Job → Batch
  | (.record req id,.fulfilled v) => resumeRecord p.form s fresh req id v
  | (.unwrapped req,.fulfilled v) => resumeReturn s fresh req v
  | (.explicit req,.fulfilled v) | (.missing req,.fulfilled v) => finishReturn s req v
  | (.wrap,.fulfilled (.scalar .undef)) =>
    some (s,[.settle 2 (.fulfilled (.object 21))])
  | (.adapter,.fulfilled (.object 21)) => resolve s 0 .undef true
  | (.emptyDone,.fulfilled (.object 32)) => report s 1 []
  | (.emptyDone,.rejected e) => report s 1 [e]
  | (.enter,.fulfilled v) => enter p.form fresh s v
  | (.passthrough,.fulfilled v) => some (s,[.settle 2 (.fulfilled v)])
  | (.passthrough,.rejected e) => report s 2 [e]
  | (.convert target,.fulfilled _) =>
    some (s,[.settle target (.fulfilled (.scalar (.number (.ofNat 3))))])
  | (.adopt source target,.fulfilled (.scalar .undef)) => relay s fresh source target
  | (.forward target child,r) => forward s target child r
  | (.check slot,r) => observe p s slot r
  | (.signal slot,.fulfilled v) | (.signal slot,.rejected v) => report s slot [v]
  | _ => none

def handle (p : Program) (fresh : Nat) (s : State) (j : Job) : Batch := do
  let (t,ops) ← dispatch p fresh s j
  return ({t with path := s.path ++ [j.1]},ops)

def accepts (p : Program) (s : State) : Bool :=
  match p.form with
  | .emptyArray => decide (s.reports = [[]] ∧ p.expected = [] ∧ s.compared = none)
  | _ => decide (s.reports = [[undef]] ∧ s.compared = some p.expected)

def driver (p : Program) : Driver := ⟨launch p.form,handle p,accepts p⟩

abbrev Executed (p : Program) (s : World) (jobs : List Job) (t : World) :=
  AsyncEdge.Execution (driver p) s jobs t

end JsProof.Test262.AsyncYieldMethod
