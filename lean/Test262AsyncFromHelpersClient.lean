import Test262AsyncFromHelpersJobs

/-!
Client-side awaits and the exact positive Script harness. Direct
for-await-of pulls and its break close the adapter without passing a
value. Rejection by next reaches the enclosing catch directly, without
a second close at the loop layer. The counter is observed at each actual
assertion, after the applicable getter or finally block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (Machine Trace)

def completeLoop (p : Program) (s : World) (dst : Nat) : Option World :=
  let suffix := match p.scenario with
    | .loop (.trap _) => [Probe.caught s.extra.caught]
    | _ => []
  let (ok,t) := checkAll s (checks p s ++ suffix)
  t.settle dst (if ok then succeed else failure)

def stepLoop (p : Program) (s : World) (src dst : Nat) (out : Async.Outcome) :
    Option World := do
  let .loop loop := p.scenario | none
  match ← s.answer src out with
  | .reject reason =>
    match loop with
    | .trap expected =>
      let t := {s with extra := {s.extra with caught := true}}
      let probe := Probe.rejection reason.value (.scalar (.text expected))
      let u := observe t probe
      if probe.ok then completeLoop p u dst else u.settle dst failure
    | _ => s.settle dst out
  | .item _ true => completeLoop p s dst
  | .item _ false =>
    -- The admitted non-breaking loops have one done or rejected result.
    -- Another pull here would require an unbounded stream driver.
    let .exit counted := loop | none
    let t := if counted then {s with extra := {s.extra with iterations := s.extra.iterations+1}}
      else s
    let (req,u) ← t.submit exitLoop (AsyncFromSync.adapter p.g.iter exitLoop)
    waiting u req dst .close

def closeLoop (p : Program) (s : World) (src dst : Nat) (out : Async.Outcome) :
    Option World := do
  match ← s.answer src out with
  | .reject _ => s.settle dst out
  | .item _ _ => completeLoop p s dst

def handle (p : Program) : AsyncFromSync.Client Kind Log :=
  fun initial src dst k out =>
    let extra := {initial.extra with reactions := initial.extra.reactions ++ [k.label]}
    let s := {initial with extra}
    match k with
    | .install site => installed s src dst site out
    | .transfer _ target => forward s dst target out
    | .firstAwait => raise p s dst out
    | .check => examine p s dst out
    | .after => afterCheck p s dst out
    | .terminal => terminal s src dst out
    | .next => stepLoop p s src dst out
    | .close => closeLoop p s src dst out
    | .report => finish s dst out

def Program.machine (p : Program) := AsyncFromSync.engine (handle p)

/-- await assert.throwsAsync(...). The subject's return path can enqueue
    an adoption immediately, or first suspend on the opening request. -/
def throwsAsync (p : Program) (s : World) (main : Nat) : Option World := do
  let (check,s) := World.allocated s
  let (subject,s) := World.allocated s
  let (req,t) ← s.request p.g first
  let t ← match p.scenario with
    | .direct _ => pure (adopt t req subject .subject)
    | .resumed _ _ => waiting t req subject .firstAwait
    | _ => none
  let (carrier,t) := World.allocated t
  let u ← link t subject carrier .carrier
  let (checked,v) ← u.link carrier .check
  waiting (adopt v checked check .assertion) check main .after

def main (p : Program) (s : World) (dst : Nat) : Option World := do
  match p.scenario with
  | .loop _ =>
    let (req,t) ← s.submit first (pull p.g.iter)
    waiting t req dst .next
  | _ => throwsAsync p s dst

def Program.start (p : Program) : Option World := do
  let (dst,s) := World.allocated {extra := {}}
  let t ← main p s dst
  let (_,u) ← t.link dst .report
  pure u

/-- Ignore fresh capability names in the public comparison. Every actual
    subscriber and the corresponding result identity remain in the Runs
    derivation. The two orders of adoption are deliberately different. -/
def schedule : Scenario → List Kind
  | .loop (.exit _) => [.next,.close,.report]
  | .loop _ => [.next,.report]
  | .direct _ =>
    [.install .subject,.install .assertion,.transfer .subject 0,.transfer .carrier 0,
      .check,.transfer .assertion 0,.after,.report]
  | .resumed _ _ =>
    [.install .assertion,.firstAwait,.install .subject,.transfer .subject 0,
      .transfer .carrier 0,.check,.transfer .assertion 0,.after,.terminal,.report]

def caught : Scenario → Bool
  | .loop (.trap _) => true
  | _ => false

def iterations : Scenario → Nat
  | .loop (.exit true) => 1
  | _ => 0

def World.idle (s : World) : Bool :=
  match s.tasks.lookup 0 with
  | some (.settled (.fulfilled (.scalar .undef))) => true
  | _ => false

def World.requests (s : World) := s.log.filterMap Trace.request

def World.results (s : World) := s.answers.map Prod.snd

end JsProof.Test262.AsyncFromHelpers
