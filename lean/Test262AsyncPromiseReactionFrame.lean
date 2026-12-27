import Test262AsyncPromiseReactionSyntax

/-!
The entry and its argument list are supplied by the reaction job. Strict and ordinary Script this are distinct from the receiver of a non-strict callback. The counter and sequence views are folds of the actual event prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Values (Text)
open Async (Outcome)

def bindUndefined (strict : Bool) : Async.Value :=
  if strict then Async.undef else globalValue

-- NewPromiseReactionJob supplies undefined, independently of the
-- receiver of the original then method. This profile uses ordinary
-- functions with no local language-mode directive.
def invoke (strict : Bool) (result : Outcome) : Frame :=
  ⟨bindUndefined strict,[PromiseMethod.value result]⟩

def Link.select (link : Link) (result : Outcome) : Handler :=
  if result.isRejection then link.err else link.ok

def activation (strict : Bool) : Job → Option Frame
  | (⟨_,_,.deferred _⟩,r) => if r.isRejection then none else some (invoke strict r)
  | (⟨_,_,.ordinary link⟩,r) =>
    match link.select r with
    | .callback _ => some (invoke strict r)
    | .done | .absent => none

theorem one_argument {strict : Bool} {job : Job} {frame : Frame}
    (entered : activation strict job = some frame) :
    frame.receiver = (if strict then Async.undef else globalValue) ∧
    frame.arguments = [PromiseMethod.value job.2] ∧ frame.arguments.length = 1 := by
  obtain ⟨⟨id,dest,target⟩,out⟩ := job
  cases target with
  | deferred =>
    cases out <;> cases entered
    cases strict <;> exact ⟨rfl,rfl,rfl⟩
  | ordinary link =>
    rw [activation] at entered
    cases h : link.select out <;> rw [h] at entered <;> cases entered
    cases strict <;> exact ⟨rfl,rfl,rfl⟩

structure View where
  fulfilled : Nat := 0
  rejected : Nat := 0
  reads : Nat := 0
  log : Text := []
  sequence : List Async.Value := []
  checks : Bool := true
  reports : List Async.Value := []
  deriving Repr

def View.next (s : View) : Event → View
  | .increment .fulfilled => {s with fulfilled := s.fulfilled+1}
  | .increment .rejected => {s with rejected := s.rejected+1}
  | .increment .constructorReads => {s with reads := s.reads+1}
  | .append text => {s with log := s.log ++ text}
  | .push v => {s with sequence := s.sequence ++ [v]}
  | .check yes => {s with checks := s.checks && yes}
  | .report v => {s with reports := s.reports ++ [v]}
  | .diagnostic msg _ => {s with reports := s.reports ++ [.scalar (.text msg)], checks := false}
  | _ => s

def view (events : List Event) : View := events.foldl View.next {}

def Core.note (w : Core) (e : Event) : Core := {w with trace := w.trace ++ [e]}

theorem extend (a b : List Event) (v : View) :
    (a ++ b).foldl View.next v = b.foldl View.next (a.foldl View.next v) := by
  induction a generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih (v.next x)

theorem after_write (w : Core) (e : Event) :
    view (w.note e).trace = (view w.trace).next e := by
  unfold view Core.note
  rw [extend]
  rfl

def View.count (s : View) : Counter → Nat
  | .fulfilled => s.fulfilled
  | .rejected => s.rejected
  | .constructorReads => s.reads

def evaluate (cfg : Config) (v : View) (frame : Frame) : Term → Async.Value
  | .literal d => .scalar d
  | .obj => objectValue
  | .expected => if cfg.expected == some true then Async.undef else globalValue
  | .receiver => frame.receiver
  | .argument => frame.arguments.head?.getD Async.undef
  | .arity => PromiseMethod.number frame.arguments.length
  | .text => .scalar (.text v.log)
  | .counter cell => PromiseMethod.number (v.count cell)
  | .length => PromiseMethod.number v.sequence.length

def test (cfg : Config) (v : View) (frame : Frame) : Probe → Bool
  | .same x y => (evaluate cfg v frame x).same (evaluate cfg v frame y)
  | .strict x y => PromiseMethod.strictEqual (evaluate cfg v frame x) (evaluate cfg v frame y)
  | .consecutive => PromiseMethod.successive 0 v.sequence

theorem receiver_iff {cfg : Config} {v : View} {r : Outcome} {expect : Bool}
    (binding : cfg.expected = some expect) :
    test cfg v (invoke cfg.strict r) (.strict .receiver .expected) = true ↔
      cfg.strict = expect := by
  cases cfg with
  | mk strict getter expected =>
    change expected = some expect at binding
    subst expected
    cases strict <;> cases expect <;> constructor <;> intro h <;> first | rfl | cases h

theorem incoming_argument (cfg : Config) (v : View) (r : Outcome) :
    evaluate cfg v (invoke cfg.strict r) .argument = PromiseMethod.value r ∧
    evaluate cfg v (invoke cfg.strict r) .arity = PromiseMethod.number 1 := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncPromiseReaction
