import Test262ForOfResultCache

/-!
The generator of next results is either a first result followed
by done, or a counter-dependent method that stops once the counter
changes. Clients use at most two pulls. The saved method is a value
outside the mutable state. Each new for-of starts from the head binding
left by its predecessor and creates a fresh Iterator Record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.ResultAccess
open GeneratorMeta (unpack)

def Trial.run (t : Trial) (prior : Scalar) : Option (Final State) :=
  match load (t.start prior) with
  | (.error _,_) => none
  | (.ok m,s) => pump (engine m t.body) [] 2 .undef s

def valid (t : Trial) (r : Final State) : Bool :=
  match t.expect,r.why with
  | .throws,.protocol .typeError => true
  | .noChecks,.exhausted => true
  | .count n,.exhausted => sameNat r.state.i n
  | .cache n k,.exhausted => sameNat r.state.i n && sameNat r.state.loads k
  | _,_ => false

inductive Task where
  | headError (head : Head)
  | loop (trial : Trial)
  deriving DecidableEq, Lean.ToExpr

inductive Answer where
  | methodError (head : Head) (base : Base) (error : Fault)
  | iterated (result : Final State)
  deriving DecidableEq

def Task.eval (prior : Scalar) : Task → Option Answer
  | .headError h => do
    let e ← getIterator (fun _ => false) h
    pure (.methodError h h.base e)
  | .loop t => do
    let r ← t.run prior
    guard (valid t r)
    pure (.iterated r)

def Answer.carry (prior : Scalar) : Answer → Scalar
  | .methodError .. => prior
  | .iterated r => r.state.x

def execute (prior : Scalar) : List Task → Option (List Answer)
  | [] => some []
  | t :: rest => do
    let a ← t.eval prior
    let answers ← execute (a.carry prior) rest
    pure (a :: answers)

inductive Step (prior : Scalar) : Task → Answer → Prop
  | missing : getIterator (fun _ => false) h = some .typeError →
      Step prior (.headError h) (.methodError h h.base .typeError)
  | loop {t : Trial} {m : Method} {s : State} {n : Nat} {r : Final State} :
      load (t.start prior) = (.ok m,s) →
      n ≤ 2 → Execution (engine m t.body) [] n .undef s r → valid t r = true →
      Step prior (.loop t) (.iterated r)

inductive History : Scalar → List Task → List Answer → Prop
  | done : History prior [] []
  | more : Step prior t a → History (a.carry prior) ts as →
      History prior (t :: ts) (a :: as)

theorem step_iff {prior t a} : Task.eval prior t = some a ↔ Step prior t a := by
  constructor
  · intro ok
    cases t with
    | headError h =>
      rw [Task.eval,pristine] at ok
      cases ok
      exact .missing (pristine _)
    | loop t =>
      rw [Task.eval] at ok
      obtain ⟨r,ran,ok⟩ := unpack ok
      cases test : valid t r with
      | false => rw [test] at ok; cases ok
      | true =>
        rw [test] at ok
        cases ok
        rw [Trial.run] at ran
        cases got : load (t.start prior) with
        | mk resolved s =>
          rw [got] at ran
          cases resolved with
          | error => cases ran
          | ok m =>
            obtain ⟨n,limit,run⟩ := sound (m := engine m t.body)
              (labels := []) (n := 2) (v := .undef) (s := s) ran
            exact .loop got limit run test
  · intro ok
    cases ok with
    | missing h =>
      rw [Task.eval,h]
      rfl
    | @loop t m s n r got le run yes =>
      have computed : t.run prior = some r := by
        rw [Trial.run,got]
        exact run.replay le
      rw [Task.eval,computed]
      change (do
        guard (valid t r)
        pure (Answer.iterated r) : Option Answer) = _
      rw [yes]
      rfl

theorem history_iff {prior ts answers} :
    execute prior ts = some answers ↔ History prior ts answers := by
  constructor
  · intro computed
    induction ts generalizing prior answers with
    | nil => cases computed; exact .done
    | cons t ts ih =>
      rw [execute] at computed
      obtain ⟨a,first,more⟩ := unpack computed
      obtain ⟨as,rest,cons⟩ := unpack more
      cases cons
      exact .more (step_iff.mp first) (ih rest)
  · intro h
    induction h with
    | done => rfl
    | more step _ ih =>
      rw [execute]
      exact GeneratorMeta.repack (step_iff.mpr step) (GeneratorMeta.repack ih rfl)

theorem History.length {prior ts answers} (h : History prior ts answers) :
    answers.length = ts.length := by
  induction h with
  | done => rfl
  | more _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.ForOf.ResultAccess
