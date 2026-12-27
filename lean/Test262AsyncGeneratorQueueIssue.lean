import Test262AsyncGeneratorQueueClosure

/-!
There is at most one outstanding generator method call. A link first creates the request promise, executes the synchronous part of the method, and installs both reactions before any explicit resolver call. A pristine external promise is reused. Scalar awaits create a settled native promise and enqueue a resume. Pending terminal reactions can overlap subsequent requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
inductive Tag where
  | resume (id : Nat)
  | client (id child : Nat)
  | finish (terminal : Nat) (last : Bool)
  deriving Repr

abbrev Job := Async.Job Tag

inductive Port where
  | idle (cursor : Cursor)
  | active (id : Nat) (link : Link) (rest : List Link) (command : Command)
  deriving Repr

structure Trace where
  seen : List Response := []
  caught : List Async.Value := []
  pending : Nat := 0
  waits : Nat := 0
  checks : Bool := true
  reports : List Async.Value := []
  deriving Repr

structure Actor where
  port : Port
  log : Trace
  deriving Repr

abbrev Batch := Actor × List (AsyncEdge.Op Tag)
abbrev World := AsyncEdge.World Tag Actor

def Trace.assertion (s : Trace) (caught : Option Async.Value) : Trace :=
  {s with caught := s.caught ++ caught.toList}

def Trace.open (s : Trace) := {s with pending := s.pending + 1}

def Trace.resumed (s : Trace) := {s with waits := s.waits + 1}

def Trace.observe (s : Trace) (r : Response) := {s with seen := s.seen ++ [r]}

def Trace.report (s : Trace) (reason : Async.Value) :=
  {s with reports := s.reports ++ [reason]}

def Command.ops (fresh id : Nat) : Command → List (AsyncEdge.Op Tag)
  | .answer _ r => [.settle id (r.result id)]
  | .pause .external _ => [.on 0 (.resume id)]
  | .pause (.scalar v) _ =>
      [.alloc,.settle fresh (.fulfilled (.scalar v)),.on fresh (.resume id)]

def Command.next (fresh : Nat) : Command → Nat
  | .pause (.scalar _) _ => fresh + 1
  | _ => fresh

def Step.submit (t : Step) (id : Nat) (s : Trace) (l : Link) (rest : List Link) : Actor :=
  ⟨.active id l rest t.command,s.assertion t.caught⟩

def release : Option Values.Datum → List (AsyncEdge.Op Tag)
  | none => []
  | some v => [.settle 0 (.fulfilled (.scalar v))]

def listeners (id child : Nat) (l : Link) (rest : List Link) : List (AsyncEdge.Op Tag) :=
  [.alloc,.on id (.client id child),.alloc,.on child (.finish (child+1) rest.isEmpty)] ++
    release l.resolve

def submit (fresh : Nat) (cursor : Cursor) (s : Trace) : List Link → Batch
  | [] => (⟨.idle cursor,s⟩,[])
  | l :: rest =>
    let t := beginRequest fresh cursor l.request
    let child := t.command.next (fresh+1)
    (t.submit fresh s.open l rest,
      .alloc :: (t.command.ops (fresh+1) fresh ++ listeners fresh child l rest))

end JsProof.Test262.AsyncGeneratorQueue
