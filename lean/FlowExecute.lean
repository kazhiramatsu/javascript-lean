import FlowEvaluate
import FlowSource
import FlowForward

/-!
Function bodies and loop iterations expand to plans. Calls in getters,
computed keys, argument expressions and finalizers go through the same
expansion and the same contract policy as direct calls. No recursion
limit is part of the judgment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Act

def discard {A} (p : Action A) : Action Unit := bind p fun _ => pure ()

def cleanup (body after : Action Unit) : Action Unit :=
  body.bind fun before =>
    after.bind fun
      | .ok _ => .done before
      | .error e => stop e

def handler (body : Action Unit) (name : Option String) (handle : Action Unit) : Action Unit :=
  body.bind fun
  | .error (.throwValue v) => scope (name.toList.map fun x => ⟨x,v,true⟩) handle
  | .error .typeError | .error .rangeError | .error .referenceError =>
    if name.isSome then .blocked "native error object" else scope [] handle
  | other => .done other

def finishCall (p : Action Unit) : Action Val :=
  p.bind fun
  | .ok _ => pure .undef
  | .error (.ret v) => pure v
  | .error .breakLoop | .error .nextLoop => .blocked "escaped loop control"
  | .error e => stop e

end Act

mutual
  def exec (m : Module) : Stmt → Action Unit
    | .skip => Act.pure ()
    | .expr e => Act.discard (eval m e)
    | .reserve writable name => Act.reserve writable name
    | .initLexical name init => Act.bind (eval m init) (Act.initLexical name)
    | .declare writable name init => Act.bind (eval m init) (Act.declare writable name)
    | .block stmts => Act.scope [] (execList m stmts)
    | .branch test yes no =>
      Act.bind (eval m test) fun v => if truth v then exec m yes else exec m no
    | .loop test body => Act.discard (.send (.iterate test body none))
    | .forLoop test update body => Act.discard (.send (.iterate test body (some update)))
    | .ret e => Act.bind (eval m e) fun v => Act.stop (.ret v)
    | .raise e => Act.bind (eval m e) fun v => Act.stop (.throwValue v)
    | .handle body name handler => Act.handler (exec m body) name (exec m handler)
    | .cleanup body after => Act.cleanup (exec m body) (exec m after)
    | .breakLoop => Act.stop .breakLoop
    | .nextLoop => Act.stop .nextLoop
  termination_by structural stmt => stmt

  def execList (m : Module) : List Stmt → Action Unit
    | [] => Act.pure ()
    | stmt :: more => Act.bind (exec m stmt) fun _ => execList m more
  termination_by structural stmts => stmts
end

def functionBody (m : Module) (fn : Decl) (receiver : Val) (args : List Val) : Action Val :=
  Act.enter (Env.params fn.params args) receiver (Act.finishCall (execList m fn.body))

def closureBody (m : Module) (fn : Closure) (receiver : Val) (args : List Val) : Action Val :=
  fn.enter args (Act.finishCall (execList m fn.body)) receiver

def loopTail (m : Module) (test : Expr) (body : Stmt) (update : Option Expr) : Action Val :=
  let next := Plan.send (W := World) (R := Reply) (Request.iterate test body update)
  match update with
  | none => next
  | some expr => Act.bind (eval m expr) fun _ => next

def iteration (m : Module) (test : Expr) (body : Stmt) (update : Option Expr) : Action Val :=
  Act.bind (eval m test) fun v =>
    if !truth v then Act.pure .undef
    else (exec m body).bind fun
      | .ok _ | .error .nextLoop => loopTail m test body update
      | .error .breakLoop => Act.pure .undef
      | .error e => Act.stop e

namespace Construction

/-- Save and restore the caller even on an abrupt exit. Only the new
instance and the constructor's heap effects survive this boundary. -/
def start (h : Heap) (fresh nt : Nat) (params : List String) (args : List Val)
    (captured : List Frame) : World :=
  ⟨h,Env.params params args :: Env.targetFrame (.object nt) :: captured,.object fresh⟩

def enter (fresh nt : Nat) (params : List String) (args : List Val)
    (captured : List Frame) (body : Action Val) : Action Val :=
  .read fun s =>
    .write (start s.heap fresh nt params args captured) (body.bind fun out =>
      .read fun t => .write {s with heap := t.heap} (.done out))

def initializeBody (m : Module) (i fresh nt : Nat) (args : List Val) : Action Val :=
  match Module.functionAt m i with
  | some fn => enter fresh nt fn.params args [] (Act.finishCall (execList m fn.body))
  | none => .read fun s =>
    match Module.nativeAt m i, closureAt s.heap i with
    | none, some fn =>
      match fn.mode with
      | .ordinary => enter fresh nt fn.params args fn.frames (Act.finishCall (execList m fn.body))
      | _ => .blocked "non-constructor body"
    | _, _ => .blocked "missing constructor body"

end Construction

def expand (m : Module) : Request → Action Val
  | .invoke id receiver args =>
    match Module.functionAt m id with
    | some fn => functionBody m fn receiver args
    | none =>
      match Module.nativeAt m id with
      | some (_,method) => Act.enter [] receiver (Module.Native.execute m method receiver args)
      | none => .read fun s =>
        match closureAt s.heap id with
        | some fn => closureBody m fn receiver args
        | none =>
          match boundAt s.heap id with
          | some b => Act.enter [] receiver (.send (.invoke b.target b.receiver (b.args ++ args)))
          | none =>
            if (s.heap.node id).isSome then Act.stop .typeError else .blocked "dangling call target"
  | .enterNew i fresh nt args => Construction.initializeBody m i fresh nt args
  | .iterate test body update => iteration m test body update

def system (m : Module) (permit : Permission := fun _ _ => True) : Machine :=
  ⟨expand m,permit⟩

def call (m : Module) (name : String) (args : List Val) (receiver : Val := .undef) : Action Val :=
  match Module.resolve m name with
  | none => .blocked "unknown entry point"
  | some id => .send (.invoke id receiver args)

def execute (m : Module) (fuel : Nat) (name : String) (args : List Val) :
    Attempt World Reply :=
  run (expand m) fuel (call m name args) (Module.initial m)

theorem entry_sound (h : execute m n name args = .done out t) :
    Runs (system m) (call m name args) (Module.initial m) out t :=
  run_sound (m := system m) h

theorem entry_complete
    (h : Runs (system m permit) (call m name args) (Module.initial m) out t) :
    ∃ n, ∀ k ≥ n, execute m k name args = .done out t := h.complete

end JsProof.Flow
