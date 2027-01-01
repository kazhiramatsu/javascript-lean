import FlowPromiseFlowQueue
import Test262PromiseFlowOrder

/-!
With an own then method, inspecting its arguments leaves every pending
slot untouched. A resolve wrapper instead installs the element handlers.
The caller's rolling sequence is advanced independently for every id.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

open AsyncPromiseDispatch (Argument)
open AsyncLedger (Step)

def probes (p : Probe) (op : Comb) : List Nat → List Nat → TrialCode (List Bool)
  | [],_ => .done []
  | _::_,[] => .done [false]
  | i::is,k::ks => .read fun _ =>
    let current := p.current op i k
    let checks := p.tests op i
    (probes p op is ks).bind fun rest => .done (current :: (checks ++ rest))

theorem probes_eq (p : Probe) (op : Comb) (is ks : List Nat) :
    effect (probes p op is ks) () = some (p.inOrder op is ks,()) := by
  induction is generalizing ks with
  | nil => rfl
  | cons i is ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      rw [probes,effect,Flow.Linear.sequence,ih,Probe.inOrder]; rfl

def setup (op : Comb) (p : Probe) (args : List Argument) : Step Unit :=
  AsyncLedger.alloc.bind fun _ =>
    (AsyncLedger.allocate true).bind fun _ =>
      if p.thenProbe then .done () else
        (enroll op false args).bind fun _ => .done ()

theorem setup_eq (op : Comb) (p : Probe) (args : List Argument) :
    store (setup op p args) {} = orderedLedger op p args := by
  rw [setup,Flow.Linear.store_then,AsyncLedger.alloc_eq,orderedLedger]
  change store _ reserve = _
  rw [Flow.Linear.store_then,AsyncLedger.allocate_eq]
  cases p.thenProbe with
  | true => rfl
  | false =>
    change store ((enroll op false args).bind fun _ => .done ()) pending = _
    rw [Flow.Linear.store_bind,enroll_eq]
    cases register op false pending args with
    | none => rfl
    | some p => cases p; rfl

def ordered (op : Comb) (p : Probe) (ids : List Nat) : TrialCode Report :=
  let args := ids.map Argument.promise
  (isolate {} (setup op p args)).bind fun world =>
    (isolate [] (notes (startTrace false ++ visits p.thenProbe 0 args))).bind fun log =>
      (probes p op ids [1,2,3]).bind fun checks =>
        .done {trace := log.2,native := true,world := world.2,checks := checks}

theorem ordered_eq (op : Comb) (p : Probe) (ids : List Nat) :
    effect (ordered op p ids) () = (orderedRun op p ids).map (fun r => (r,())) := by
  rw [ordered,orderedRun]
  dsimp only
  rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,setup_eq]
  cases orderedLedger op p (ids.map Argument.promise) with
  | none => rfl
  | some world =>
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,notes_eq]
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [Flow.Linear.sequence,probes_eq]
    rfl

end JsProof.Test262.PromiseFlowComposition
