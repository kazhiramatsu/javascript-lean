import Test262AsyncGeneratorQueueReaction

/-!
The interpreter and its acceptance criterion are independent of the four-job-per-link search bound. A drained queue alone cannot pass. Every link must have returned to its callback, all handler chains must have delivered their final jobs, and exactly one successful $DONE invocation must have been recorded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
def Port.quiet : Port → Bool
  | .idle .. => true
  | _ => false

def verified : List Async.Value → Bool
  | [] => true
  | e :: rest => e.same (.object 0) && verified rest

def Actor.accept (s : Actor) : Bool :=
  s.port.quiet && s.log.checks && verified s.log.caught &&
    decide (s.log.pending = 0) && decide (s.log.reports = [Async.undef])

def Program.launch (p : Program) : Batch :=
  match p.setup.promise with
  | .none => submit 0 (.start p.body) {} p.links
  | _ =>
    let first := submit 1 (.start p.body) {} p.links
    (first.1,.alloc :: first.2)

def Program.engine (p : Program) : AsyncEdge.Driver Tag Actor :=
  ⟨some p.launch,advance,Actor.accept⟩

def Program.check (p : Program) := p.engine.check (4*p.links.length)

def Program.Passes (p : Program) : Prop := p.engine.Passes

def Port.remaining : Port → List Link
  | .idle .. => []
  | .active _ l rest _ => l :: rest

def expected (links : List Link) := links.map (fun l => l.expected.response)

def Actor.transcript (s : Actor) := s.log.seen ++ expected s.port.remaining

def Port.credit : Port → Nat
  | .idle .. => 0
  | .active _ _ rest action => action.rank + 1 + 4 * rest.length

def Actor.credit (s : Actor) := s.log.pending + s.port.credit

def Port.count : Port → Nat
  | .idle .. => 0
  | .active .. => 1

def Actor.score (s : Actor) := 2 * s.log.seen.length + s.port.count + s.log.waits

end JsProof.Test262.AsyncGeneratorQueue
