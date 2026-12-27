import Test262TlaIterator

/-!
Big-step control over a FIFO of suspended computations. Every statement
may return an unsupported result, complete normally or throw. Only the
module execution capability's normal settlement earns a successful check.
The namespace promise returned by a host import is outside this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait

def proceed (answer : Answer) (k : V → World → Answer) : Answer := do
  let (r,w) ← answer
  match r with
  | .fulfilled v => k v w
  | .rejected _ => return (r,w)

def finishFinally (before : Outcome) : Outcome → Outcome
  | .fulfilled _ => before
  | .rejected v => .rejected v

def recover (binding : Option String) (handler : World → Answer)
    (r : Outcome) (w : World) : Answer :=
  match binding,r with
  | some x,.rejected reason => scopeExit (some x) (handler (w.enter x (some reason)))
  | _,_ => some (r,w)

def protect (answer : Answer) (name : Option String)
    (handler finalizer : World → Answer) : Answer := do
  let (r,w) ← answer
  let (r,w) ← recover name handler r w
  let (f,w) ← finalizer w
  return (finishFinally r f,w)

def observe (w : World) (equal : Bool) (left right : Expr) : Answer :=
  proceed (evaluate w left) fun a w =>
  proceed (evaluate w right) fun b w =>
    if a.same b == equal then some (normal,w)
    else some (.rejected (.testError w.next),{w with next := w.next+1})

def initializeBinding (w : World) (kind : Decl) (x : String) (init : Init) : Answer := do
  let input ← match init with
    | .absent =>
      if kind == .variable || kind == .factory then some none
      else some (some (normal,w))
    | .direct e => (evaluate w e).map some
    | .missingProperty e =>
      let (_,w) := w.ref (.fresh .plain)
      (evaluate w e).map some
  match input with
  | none => return (normal,w)
  | some (.rejected err,w) => return (.rejected err,w)
  | some (.fulfilled v,w) => return (normal,← w.bind (kind != .variable) x v)

def derive (w : World) (x f : String) (arg : Expr) : Answer := do
  -- Check the inner class name before evaluating its heritage.
  let w := if x == "*default*" then w else w.enter x none
  let fn ← lookup f w.env
  let (r,w) ← evaluate w arg
  let w ← if x == "*default*" then some w else w.exit
  let .fulfilled _ := r | return (r,w)
  let (ctor,w) ← heritage w fn
  return (normal,← w.bind true x ctor)

def branch (w : World) (test : Expr) (yes no : World → Answer) : Answer :=
  proceed (evaluate w test) fun v w => if v.truth then yes w else no w

def loop (w : World) (init : World → Answer) (binding : Option String)
    (test : Expr) (body : World → Answer) : Answer :=
  let w := match binding with
    | none => w
    | some x => w.enter x (some undef)
  scopeExit binding (proceed (init w) fun _ next =>
    branch next test body (fun last => some (normal,last)))

-- Completion values of expression statements are unobservable in the
-- final namespace. Every abrupt result preserves the state at the throw.
def run : Code → World → Answer
  | .empty, w | .publish .., w => some (normal,w)
  | .declare kind x init, w => initializeBinding w kind x init
  | .derive x f arg, w => derive w x f arg
  | .eval op e, w => proceed (evaluate w e) fun v w => some (.fulfilled (unary w v op),w)
  | .raise e, w => proceed (evaluate w e) fun v w => some (.rejected v,w)
  | .observe equal a b, w => observe w equal a b
  | .seq a b, w => proceed (run a w) fun _ next => run b next
  | .branch test yes no, w => branch w test (run yes) (run no)
  | .attempt b name h f, w => protect (run b w) name (run h) (run f)
  | .loop init binding test _ b, w => loop w (run init) binding test (run b)
  | .each k head expr b, w => iterate (run b) w k head expr

def moduleResult : Outcome → Outcome
  | .fulfilled _ => normal
  | .rejected reason => .rejected reason

def execute (code : Code) : Answer := do
  guard code.valid
  let start ← instantiate (code.collect {})
  let (r,w) ← run code start
  let (out,c) ← complete w.clock (moduleResult r)
  return (out,{w with clock := c})

def check (code : Code) : Bool :=
  match execute code with
  | some (.fulfilled (.scalar .undef),_) => true
  | _ => false

end JsProof.Test262.ModuleAwait
