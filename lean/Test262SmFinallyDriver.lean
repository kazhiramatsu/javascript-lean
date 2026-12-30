import Test262SmFinallyReply

/-!
Outer Script state including caught and the last v. A throwing invocation leaves the previous value in v. Opening another generator is allowed only after completion. Every request must perform exactly two successful checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFinally
open Objects
open GeneratorMeta (V Store key num flag objectProto)
open GeneratorControl (Flow Trace drive)
open YieldDelegate (Request)

inductive Reset where
  | keep
  | declare
  | clear
  deriving Repr, Lean.ToExpr

inductive Action where
  | begin (body : Code) (reset : Reset)
  | inspect (q : Query) (expect : Expect)
  deriving Repr, Lean.ToExpr

abbrev Program := List Action

structure Memory where
  current : State
  f : ObjectId := 0
  g : ObjectId := 0
  last : Option ObjectId := none
  caught : Option Bool := none
  checked : Nat := 0

def initial : Memory := {current := ⟨.closed,GeneratorMeta.intrinsicHeap⟩}

def Memory.closed (s : Memory) := match s.current.phase with | .closed => true | _ => false

def ready (s : Memory) (body : Code) (reset : Reset) : Bool :=
  s.closed && body.valid false false && match reset with
    | .clear => s.caught.isSome
    | _ => true

def beginWith (s : Memory) (c : Code) (reset : Reset) : Memory :=
  let made := launch s.current.store
  let flag := match reset with | .keep => s.caught | _ => some false
  {s with current := start made.heap c,f := made.f,g := made.g,caught := flag}

def stored (s : Memory) (out : Answer) : Memory :=
  let t := {s with current := out.2,checked := s.checked + 2}
  match out.1 with
  | .normal i => {t with last := some i}
  | .throwValue _ => {t with caught := some true}
  | .typeError => t

def enabled (s : Memory) : Expect → Bool
  | .result .. => true
  | .failure .. => match s.caught with | some false => true | _ => false

abbrev inherited (s : Memory) (q : Query) :=
  search s.current.store s.g (key q.method.name) 3 =
    some (some ⟨GeneratorMeta.generatorProto,.data (.object q.method.id) true false true⟩)

def bound (s : Memory) (q : Query) :=
  decide (search s.current.store s.g (key q.method.name) 3 =
    some (some ⟨GeneratorMeta.generatorProto,.data (.object q.method.id) true false true⟩))

theorem method_read {s q} (ok : inherited s q) (call : Calls Unit) :
    Get call s.current.store s.g (key q.method.name) (.object s.g) 3
      (.normal (.object q.method.id),s.current.store) :=
  ⟨_,search_iff.mpr ok,.data⟩

def step (s : Memory) : Action → Option Memory
  | .begin c reset =>
    if ready s c reset then some (beginWith s c reset) else none
  | .inspect q expected => do
    guard (bound s q && enabled s expected)
    let ans ← invoke s.current q.request
    guard (check expected ans)
    pure (stored s ans)

inductive Checked (s : Memory) : Action → Memory → Prop where
  | begin : ready s c reset = true → Checked s (.begin c reset) (beginWith s c reset)
  | inspect : inherited s q → enabled s expected = true →
      Invoked s.current q.request ans → Observed expected ans →
      Checked s (.inspect q expected) (stored s ans)

theorem step_iff {s a t} : step s a = some t ↔ Checked s a t := by
  constructor
  · intro ok
    cases a with
    | begin c flag =>
      rw [step] at ok
      split at ok
      · cases ok
        exact .begin ‹_›
      · cases ok
    | inspect q expected =>
      rw [step] at ok
      obtain ⟨_,allowed,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨out,called,ok⟩ := YieldDelegate.unpack ok
      obtain ⟨_,valid,ok⟩ := YieldDelegate.unpack ok
      cases ok
      have input := GeneratorMeta.guarded allowed
      rw [Bool.and_eq_true] at input
      exact .inspect (of_decide_eq_true input.1) input.2 (invoke_iff.mp called)
        (check_iff.mp (GeneratorMeta.guarded valid))
  · intro checked
    cases checked with
    | begin ok => rw [step,ite_eq_left ok]
    | @inspect q expected out method acceptable call result =>
      have first : bound s q = true := decide_eq_true method
      rw [step,first,acceptable]
      change (invoke s.current q.request >>= fun a =>
        (guard (check expected a = true) >>= fun _ => some (stored s a))) = _
      rw [invoke_iff.mpr call]
      change (guard (check expected out = true) >>= fun _ => some (stored s out)) = _
      rw [check_iff.mpr result]
      rfl

theorem abrupt {s q reason t} (ran : Checked s (.inspect q (.failure reason)) t) :
    s.caught = some false ∧ t.caught = some true ∧ t.last = s.last := by
  cases ran with
  | @inspect _ _ out _ allowed _ got =>
    change out.1 = Completion.throwValue (num reason) at got
    unfold stored
    rw [got]
    have cleared : s.caught = some false := by
      change (match s.caught with | some false => true | _ => false) = true at allowed
      split at allowed
      · assumption
      · cases allowed
    exact ⟨cleared,rfl,rfl⟩

def run (s : Memory) : Program → Option Memory
  | [] => some s
  | a :: rest => step s a >>= fun t => run t rest

inductive Steps : Memory → Program → Memory → Prop where
  | nil : Steps s [] s
  | cons : Checked s a t → Steps t rest u → Steps s (a :: rest) u

theorem run_iff {s p t} : run s p = some t ↔ Steps s p t := by
  constructor
  · induction p generalizing s with
    | nil => intro eq;cases eq;exact .nil
    | cons a rest ih =>
      intro ok
      rw [run] at ok
      obtain ⟨u,did,tail⟩ := YieldDelegate.unpack ok
      exact .cons (step_iff.mp did) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons did _ ih =>
      rw [run,step_iff.mpr did]
      exact ih

def checks : Program → Nat
  | [] => 0
  | .begin .. :: rest => checks rest
  | .inspect .. :: rest => 2 + checks rest

theorem exact_count {s p t} (steps : Steps s p t) : t.checked = s.checked + checks p := by
  induction steps with
  | nil => rfl
  | cons did _ ih =>
    cases did with
    | begin => exact ih
    | @inspect _ _ out _ _ _ _ =>
      rw [ih,checks,← Nat.add_assoc]
      unfold stored
      cases out.1 <;> rfl

def approved (p : Program) :=
  match run initial p with
  | none => false
  | some t => t.closed && decide (0 < t.checked)

def Runs (p : Program) :=
  ∃ t, Steps initial p t ∧ t.closed = true ∧ 0 < t.checked

theorem approved_iff : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    unfold approved at ok
    split at ok
    · cases ok
    · rename_i t run
      rw [Bool.and_eq_true] at ok
      exact ⟨_,run_iff.mp run,ok.1,of_decide_eq_true ok.2⟩
  · rintro ⟨t,steps,closed,yes⟩
    rw [approved,run_iff.mpr steps]
    change (t.closed && decide (0 < t.checked)) = true
    rw [closed,decide_eq_true yes]
    rfl

end JsProof.Test262.SmFinally
