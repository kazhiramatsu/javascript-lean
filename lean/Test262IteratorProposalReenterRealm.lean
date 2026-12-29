import Test262IteratorProposalGetter
import Test262IteratorProposalCountsRealm

/-! A source getter supplies the function that increments a counter,
then resumes the very helper that is executing the source step. The
increment precedes the nested lookup. Unsupported transitions mark
the trace invalid. They cannot witness the asserted exception. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalReenter
open Objects
open IteratorTrace (Cell Memory Response data save root nextFn stuck)
open IteratorPlan (staticRead static_get)
open IteratorProposalGetter (getter receiver callback helper literal record obtainFn)
open IteratorProposalCounts (increment)
open Keyed.Constructor (nextKey)
open Iteration.Helper (phase)
open Iteration.Proposal

def write (h : Memory) (n : Values.Number) : Memory :=
  save h {(data h) with locals := [("calls",true,.primitive (.number n))]}

def home := write (literal root) (.ofNat 0)

def reenter (h : Memory) : Response :=
  if staticRead h helper nextKey = some (.object nextFn) then
    match h.extra.phase with
    | .executing => (.typeError,h)
    | _ => stuck h
  else stuck h

def action (h : Memory) : Response :=
  match (data h).locals with
  | [(_,_,.primitive (.number count))] =>
    match increment count with
    | some n => reenter (write h n)
    | none => stuck h
  | _ => stuck h

def ops := IteratorProposalGetter.hooks id action
def machine := IteratorProposalGetter.machine id action
def ready := (obtainFn id home).2
def waiting := (IteratorProposalDirect.lazy ready).2
def inside := phase waiting .executing
def counted := write inside (.ofNat 1)
def finished := phase counted .completed

theorem captured :
    home.node callback = none ∧
    Iteration.Captured ops home receiver (.normal record,ready) :=
  IteratorProposalGetter.captured (proto := root) (h := home) rfl id action rfl

def Lookup (h : Memory) := Get ops.call h helper nextKey (.object helper)
  h.nodes.length (.normal (.object nextFn),h)

set_option exponentiation.threshold 4096 in
theorem increment_one : increment (.ofNat 0) = some (.ofNat 1) := by decide +kernel

theorem incremented :
    increment (.ofNat 0) = some (.ofNat 1) ∧
    (data waiting).locals = [("calls",true,.primitive (.number (.ofNat 0)))] ∧
    action inside = reenter counted := by
  refine ⟨increment_one,rfl,?_⟩
  unfold action
  have localCount : (data inside).locals = [("calls",true,.primitive (.number (.ofNat 0)))] := rfl
  rw [localCount]
  dsimp only
  rw [increment_one]
  rfl

theorem nested (saved : Option Iteration.Proposal.Cursor) :
    Lookup counted ∧ reenter counted = (.typeError,counted) ∧
    Group.Resumed machine counted saved .next (saved,.typeError,counted) :=
  ⟨static_get rfl _,rfl,.busy rfl⟩

theorem failed :
    Iteration.Moved ops true record inside (.failed .advance .typeError,counted) := by
  apply Iteration.Moved.callError
  rw [Iteration.advance,ops,IteratorProposalGetter.called id action,incremented.2.2,(nested none).2.1]

theorem outer (c : Iteration.Proposal.Cursor) :
    Lookup waiting ∧
    Group.Resumed machine waiting (some c) .next (none,.typeError,finished) ∧
    (data finished).locals = [("calls",true,.primitive (.number (.ofNat 1)))] ∧
    (data finished).invalid = false ∧ finished.extra.phase = .completed :=
  ⟨static_get rfl _,.first rfl (.observed (.stopped failed rfl) rfl),rfl,rfl,rfl⟩

end JsProof.Test262.IteratorProposalReenter
