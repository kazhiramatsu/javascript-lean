import Test262AtomicSignalEffects

/-!
Blocking getReport consumes successful reports in publication order. Every finite number of initial polls is admitted. A clock failure stops after one read and leaves the successful wait status unconsumed. The missed-notification prefix makes no scheduling or status assumption on its worker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open AtomicAgent (Mail Steps Event initial sent)
open AsyncAtomicWake (attempt retry)

def readLog : List Check → List Text
  | [] => []
  | .get x::tail => x::readLog tail
  | _::tail => readLog tail

def reports (kind : Style) (r : Sample) :=
  if kind.measures then [r.report,notifiedText] else [notifiedText]

def unread : Branch → List Text
  | .delayed => [notifiedText]
  | _ => []

def goalMail (kind : Style) (r : Sample) (b : Branch) : Mail :=
  {active := true,observed := true,left := true,received := readLog (observations kind r b),
                   buffered := unread b}

def drains (kind : Style) (r : Sample) (b : Branch) (i j : Nat) : List Event :=
  let get := fun t n => attempt t (decide (n = 0)) (n-1)
  if kind.measures then get r.report i ++
    ((if b = .delayed then [.send notifiedText] else get notifiedText j) ++ [.leave])
  else get notifiedText i ++ [.leave]

def parent (kind : Style) (r : Sample) (b : Branch) (n i j : Nat) :=
  (List.replicate n (Event.load false) ++ [.announce,.load true]) ++ drains kind r b i j

theorem announced (xs : List Text) (n : Nat) :
    Steps (initial xs) (List.replicate n (.load false) ++ [.announce,.load true])
      {active := true,observed := true,future := xs} := by
  induction n with
  | zero => exact .cons (.announce rfl) (.cons (.see rfl rfl) .done)
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .cons (.spin rfl rfl) ih

theorem posted (kind : Style) (r : Sample) (b : Branch) (n i j : Nat)
    (seen : b ≠ .missed) (late : b = .delayed → kind = .elapsed) :
    Steps (initial (reports kind r)) (parent kind r b n i j) (goalMail kind r b) := by
  unfold parent
  refine (announced _ _).append ?_
  let once : Mail := {active := true,observed := true,future := [notifiedText]}
  let both : Mail := {once with future := [r.report,notifiedText]}
  let tail : Mail := {once with received := [r.report]}
  have single := retry once notifiedText [] rfl rfl rfl rfl rfl (decide (i = 0)) (i-1)
  have start : Steps both (attempt r.report (decide (i = 0)) (i-1)) tail :=
    retry both r.report [notifiedText] rfl rfl rfl rfl rfl (decide (i = 0)) (i-1)
  have finish := retry tail notifiedText [] rfl rfl rfl rfl rfl (decide (j = 0)) (j-1)
  cases b with
  | missed => exact False.elim (seen rfl)
  | delayed =>
    cases late rfl
    exact start.append (.cons (.send rfl rfl rfl) (.cons (.leave rfl rfl rfl) .done))
  | done =>
    cases kind with
    | absent | renotify => exact single.append (.cons (.leave rfl rfl rfl) .done)
    | elapsed => exact start.append (finish.append (.cons (.leave rfl rfl rfl) .done))

theorem accounted (run : Steps (initial xs) log m) (closed : m.left = true) :
    sent log = xs ∧ m.received ++ m.buffered = xs := by
  have all := run.preserves (AtomicAgent.initial_ok _)
  have none := (all.closed closed).2
  have post := run.produced
  have split := all.split
  rw [none,List.append_nil] at post split
  exact ⟨post.symm,split⟩

theorem delivered (kind : Style) (pos : Position) (r : Sample)
    (awake : pos ≠ .afterNotify) (n i j : Nat) :
    let result := classify kind pos r
    let log := parent kind r result n i j
    Steps (initial (reports kind r)) log (goalMail kind r result) ∧
    sent log = reports kind r ∧
    readLog (observations kind r result) ++ unread result = reports kind r := by
  have seen : classify kind pos r ≠ .missed := fun h => awake ((missed_iff ..).mp h)
  have late : classify kind pos r = .delayed → kind = .elapsed :=
    fun h => ((delayed_iff ..).mp h).2.1
  have steps := posted kind r _ n i j seen late
  exact ⟨steps,accounted steps rfl⟩

end JsProof.Test262.AtomicSignal
