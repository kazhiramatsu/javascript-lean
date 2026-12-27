import Test262AsyncConstructCreate
import Test262AsyncGeneratorRequestsBuffer

/-!
Allocate all method promises in their actual source order. In a
single-yield dynamic function, resuming the yield with the queued next
finishes the empty tail and returns an undefined done record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open Values (Text Datum)
open AsyncGeneratorQueue (Response beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Async (undef)

structure Expect where
  value : Datum
  done : Bool
  deriving Repr, Lean.ToExpr

def Expect.reply (e : Expect) : Response := .item (.scalar e.value) e.done

structure Call where
  entry : Entry
  strings : List Text
  inputs : List Datum
  first : Option Expect
  last : Expect
  deriving Repr, Lean.ToExpr

inductive Program where
  | early (e : Example)
  | invoke (c : Call)
  deriving Repr, Lean.ToExpr

inductive Task where
  | yieldValue | compare (id dst : Nat)
  | rejection | forward | report (dst : Nat)
  deriving Repr, DecidableEq

structure Actor where
  queue : Buffer := {}
  checks : List Bool := []
  reports : List Async.Value := []
  history : List Task := []

abbrev Op := AsyncEdge.Op Task
abbrev Transition := Option (Actor × List Op)
abbrev World := AsyncEdge.World Task Actor

def checkResult (id dst : Nat) (last : Bool) : List Op :=
  [.alloc,.on id (.compare id dst),.alloc,.on dst (if last then .report (dst+1) else .forward)]

def begin (a : Call) : Transition := do
  let .executable c ← create a.entry a.strings | none
  let request := ({} : Buffer).push 0
  match (← firstStep c a.inputs),a.first with
  | .complete,none =>
    let ⟨.answer .completed response,none⟩ := beginRequest 0 (.start .empty) .next | none
    pure ({queue := request.reply 0 response []},
      .alloc :: .settle 0 (response.result 0) :: checkResult 0 1 true)
  | .produce v,some _ =>
    -- Queue another next before the first await reaction.
    let ⟨.pause (.scalar arg) (.yielding _),none⟩ :=
      beginRequest 0 (.start (.one v .propagate)) .next | none
    pure ({queue := request.push 4},
      [.alloc,.alloc,.settle 1 (.fulfilled (.scalar arg)),.on 1 .yieldValue] ++
        checkResult 0 2 false ++ [.alloc] ++ checkResult 4 5 true)
  | _,_ => none

def start : Program → Transition
  | .invoke a => begin a
  | .early e => do
    let _ ← attempt e
    let r := Response.reject (.object 3)
    pure ({queue := (({} : Buffer).push 0).reply 0 r [],checks := [throwsCorrect]},
      [.alloc,.settle 0 (r.result 0),.alloc,.on 0 .rejection,.alloc,.on 1 (.report 2)])

theorem throws_before_jobs {e : Example} {s : Actor} {ops}
    (h : start (.early e) = some (s,ops)) :
    ∃ feature, attempt e = some feature ∧ s.checks = [true] ∧
      s.queue.delivered = [(0,.reject (.object 3))] ∧ s.history = [] ∧ s.reports = [] := by
  obtain ⟨feature,ok,h⟩ := AsyncEdge.bind_some h
  cases h
  exact ⟨feature,ok,rfl,rfl,rfl,rfl⟩

theorem waiting (v : Datum) (first last : Expect) (entry : Entry) (strings : List Text)
    (inputs : List Datum) (code : GeneratorMeta.Code)
    (compiled : compile strings = some (.executable code))
    (value : firstStep code inputs = some (.produce v)) :
    ∃ s ops, begin ⟨entry,strings,inputs,some first,last⟩ = some (s,ops) ∧
      s.queue.pending = [0,4] ∧ s.queue.delivered = [] ∧ s.checks = [] := by
  unfold begin
  rw [call_or_construct,compiled]
  change ∃ s ops, (firstStep code inputs >>= _) = some (s,ops) ∧ _
  rw [value]
  exact ⟨_,_,rfl,rfl,rfl,rfl⟩

def yieldValue (s : Actor) (out : Async.Outcome) : Transition := do
  let [first,last] := s.queue.pending | none
  let ⟨.answer .completed r,none⟩ := resume first (.yielding .completed) out | none
  pure ({s with queue := (s.queue.reply first r [last]).close},
    [.settle first (r.result first),.settle last (ended.result last)])

theorem completes_in_order {s : Actor} {x y : Nat} (pending : s.queue.pending = [x,y])
    (v : Async.Value) :
    let first := Response.item v false
    yieldValue s (.fulfilled v) = some
      ({s with queue := (s.queue.reply x first [y]).close},
       [.settle x (first.result x),.settle y (ended.result y)]) ∧
    (s.queue.reply x first [y]).close.delivered =
      s.queue.delivered ++ [(x,first),(y,ended)] := by
  dsimp only
  constructor
  · unfold yieldValue; rw [pending]; rfl
  · change (s.queue.delivered ++ [_]) ++ [_] = _
    rw [List.append_assoc]; rfl

end JsProof.Test262.AsyncConstruct
