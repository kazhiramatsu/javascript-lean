import Test262RegExpGlobalStep

/-! An arbitrary finite sequence of fresh literals, outer count resets,
public global flag assignments and calls. Each call must complete and
pass its own assertion before the next statement executes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGlobal
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpClosures (localVar)
open RegExpExecArguments (counted)
open RegExpMatch (resolve Resolved resolved)
open StringMatchIterator (builtinExec)

inductive Statement where
  | fresh (source : RegExpSyntax.Literal)
  | clear
  | flag (value : Operand)
  | probe (s : Text) (expected : Datum)
  deriving Lean.ToExpr

structure Program where
  body : Function
  statements : List Statement
  deriving Lean.ToExpr

def path (r : Receiver) := RegExpProtocol.Kind.matches.path r.id

def step (fn : ObjectId) (f : Function) (x : Frame) : Statement → Option Frame
  | .fresh source => create fn x.heap source
  | .clear => some {x with heap := reset f x.heap}
  | .flag operand => do
    let r ← x.receiver
    return {x with heap := ← store x.heap r .global operand}
  | .probe s want => do
    let r ← x.receiver
    if resolve x.heap (path r) then
      let t ← invoke (ops fn f r) r.id x.heap s
      if counted t f.counter want then return {x with heap := t} else none
    else none

inductive Step (fn : ObjectId) (f : Function) (x : Frame) : Statement → Frame → Prop where
  | fresh : Created fn x.heap source y → Step fn f x (.fresh source) y
  | clear : localVar (reset f x.heap) f.counter = some (.primitive (.number .posZero)) →
      Step fn f x .clear {x with heap := reset f x.heap}
  | flag : x.receiver = some r → Stored x.heap r .global operand t →
      Step fn f x (.flag operand) {x with heap := t}
  | probe : x.receiver = some r → Resolved x.heap (path r) →
      Invoked (ops fn f r) r.id x.heap s t →
      localVar t f.counter = some (.primitive d) → Harness.same d want = true →
      Step fn f x (.probe s want) {x with heap := t}

theorem stepped (ok : step fn f x stmt = some y) : Step fn f x stmt y := by
  cases stmt with
  | fresh => exact .fresh (created ok)
  | clear => cases ok;exact .clear (reset_count ..)
  | flag =>
    rw [step] at ok
    obtain ⟨r,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,write,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .flag found (stored write)
  | probe s want =>
    rw [step] at ok
    obtain ⟨r,found,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes =>
      obtain ⟨t,ran,done⟩ := Assign.bind_some_iff.mp rest
      split at done
      next observed =>
        cases done
        unfold counted at observed
        cases read : t.extra.read f.counter with
        | none => rw [read] at observed;cases observed
        | some v =>
          rw [read] at observed
          cases v with
          | symbol | object => cases observed
          | primitive d => exact .probe found (resolved yes) (invoked ran) read observed
      next => cases done
    next => cases rest

def run (fn : ObjectId) (f : Function) : Frame → List Statement → Option Frame
  | x,[] => some x
  | x,s :: rest => (step fn f x s).bind fun t => run fn f t rest

inductive Script (fn : ObjectId) (f : Function) : Frame → List Statement → Frame → Prop where
  | nil : Script fn f x [] x
  | cons : Step fn f x s t → Script fn f t rest y → Script fn f x (s :: rest) y

theorem trace (ok : run fn f x statements = some y) : Script fn f x statements y := by
  induction statements generalizing x with
  | nil => cases ok;exact .nil
  | cons s rest ih =>
    rw [run] at ok
    obtain ⟨t,first,last⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih last)

def fn := (begin RegExpAttributes.initial.heap).1
def initial : Frame := ⟨(begin RegExpAttributes.initial.heap).2,none⟩

theorem distinct : fn ≠ builtinExec := by intro eq;cases eq

def check (p : Program) := (run fn p.body initial p.statements).isSome

def Verified (p : Program) :=
  (∀ r i s h out, RegExpExec.call (ops fn p.body r).exec i s (.object fn) h = some out →
    Called p.body h out) ∧ ∃ y, Script fn p.body initial p.statements y

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨fun _ _ _ _ _ hit => custom distinct hit,?_⟩
  cases hit : run fn p.body initial p.statements with
  | none => rw [check,hit] at ok;cases ok
  | some y => exact ⟨y,trace hit⟩

end JsProof.Test262.RegExpGlobal
