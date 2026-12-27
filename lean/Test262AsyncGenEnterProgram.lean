import Test262AsyncGenEnterSequence

/-!
Each observer uses the value captured from the freshly created
function before any call. Timing tests require inequality with
the original instance prototype. Replacement tests require identity
with the prototype *of* the original instance prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open Objects
open GeneratorMeta (V Store)

inductive Payload where
  | undef | null | flag (x : Bool) | text (s : Values.Text) | symbol | number (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def Payload.eval (next : Nat) : Payload → V
  | .undef => .undef
  | .null => .primitive .null
  | .flag b => .primitive (.flag b)
  | .text t => .primitive (.text t)
  | .symbol => .symbol (next+1)
  | .number n => GeneratorMeta.num n

def Payload.label : Payload → String
  | .undef => "undefined"
  | .null => "null"
  | .flag _ => "a Boolean"
  | .text _ => "a String"
  | .symbol => "a Symbol"
  | .number _ => "a Number"

/-- Slot writes occur before their corresponding calls. The call
index is also a fresh identity for Symbol() when the payload needs one. -/
def requests (next : Nat) : List Payload → List Source
  | [] => []
  | v :: vs => .external (v.eval next) :: requests (next + 1) vs

theorem requests_count (next : Nat) (vs : List Payload) :
    (requests next vs).length = vs.length := by
  induction vs generalizing next with
  | nil => rfl
  | cons v vs ih => exact congrArg Nat.succ (ih (next+1))

theorem requests_reset {next vs src} (seen : src ∈ requests next vs) : Source.Reset src := by
  induction vs generalizing next with
  | nil => cases seen
  | cons v vs ih =>
    cases seen with
    | head => intro g old; cases v <;> rfl
    | tail _ hit => exact ih hit

inductive Profile where
  | timing | localFallback | otherFallback
  deriving DecidableEq, Lean.ToExpr

inductive Program where
  | timing (k : Family) (declaration : Bool)
  | fallback (foreign : Bool) (first : Payload) (tail : List Payload)
  deriving DecidableEq, Lean.ToExpr

def Program.profile : Program → Profile
  | .timing .. => .timing
  | .fallback false .. => .localFallback
  | .fallback true .. => .otherFallback

def Program.fn : Program → Factory
  | .timing k _ => ⟨k,false,"g"⟩
  | .fallback false .. => ⟨.asyn,false,"fn"⟩
  | .fallback true .. => ⟨.asyn,true,""⟩

def timingSource := Source.initializer (.primitive .null) .undef

def Program.calls : Program → List Source
  | .timing .. => [timingSource]
  | .fallback _ first rest => requests 0 (first :: rest)

def Program.count : Program → Nat
  | .timing .. => 1
  | .fallback _ _ rest => rest.length + 1

theorem Program.nonempty (p : Program) : p.count > 0 := by
  cases p <;> exact Nat.succ_pos _

theorem Program.calls_count (p : Program) : p.calls.length = p.count := by
  cases p with
  | timing => rfl
  | fallback _ a as => exact requests_count 0 (a :: as)

theorem Program.reset (p : Program) : ∀ s ∈ p.calls, s.Reset := by
  intro s h
  cases p with
  | timing =>
    cases h with
    | head => intro g old; rfl
    | tail _ impossible => cases impossible
  | fallback _ a as => exact requests_reset (next := 0) (vs := a :: as) h

def Program.capture : Program → Option ObjectId
  | .timing k b => do
    let .object old ← saved (Program.timing k b).fn.create | none
    return old
  | .fallback f x xs => parentOfSaved (Program.fallback f x xs).fn.create

def Program.shouldMatch : Program → Bool
  | .timing .. => false
  | .fallback .. => true

def Program.agrees (p : Program) (expectedParent : ObjectId) (x : Observation) : Bool :=
  decide (x.parent = expectedParent) == p.shouldMatch

def Program.reference (p : Program) : ObjectId :=
  if p.shouldMatch then p.fn.defaultProto else originals

theorem Program.captured (p : Program) : p.capture = some p.reference := by
  cases p with
  | timing => rfl
  | fallback f a as => exact (fresh (Program.fallback f a as).fn).2.2.2.1

theorem Program.matches_reference (p : Program) (x : Observation)
    (hit : x.parent = p.fn.defaultProto) : p.agrees p.reference x = true := by
  rw [agrees,reference,hit]
  cases h : p.shouldMatch with
  | false => rw [ite_eq_right Bool.false_ne_true,decide_eq_false (fresh p.fn).2.2.2.2]; rfl
  | true => rw [ite_eq_left rfl,decide_eq_true rfl]; rfl

abbrev History (p : Program) := Trace p.fn p.fn.create (.object originals) p.calls

def Program.evaluate (p : Program) : Option (List Observation × Store) := do
  let expectedParent ← p.capture
  let (xs,t) ← applyAll p.fn p.fn.create p.calls
  guard (xs.all (p.agrees expectedParent))
  return (xs,t)

theorem all_agree {p : Program} {xs : List Observation} {t : Store}
    (history : History p xs t) : xs.all (p.agrees p.reference) = true := by
  suffices ∀ ys : List Observation, (∀ y ∈ ys, y.parent = p.fn.defaultProto) →
      ys.all (p.agrees p.reference) = true from
    this xs fun _ h => history.fallback p.reset h
  intro ys
  induction ys with
  | nil => intro _; rfl
  | cons y ys ih =>
    intro each
    rw [List.all_cons,p.matches_reference y (each y (.head _))]
    exact ih fun z h => each z (.tail _ h)

theorem evaluate_iff {p : Program} {xs t} : p.evaluate = some (xs,t) ↔ History p xs t := by
  obtain ⟨ys,u,ok⟩ := total p.fn (fresh p.fn).1 p.calls
  have replay : p.evaluate = some (ys,u) := by
    rw [Program.evaluate,p.captured]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [ok.replay]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [all_agree ok]
    rfl
  constructor
  · intro h
    cases Option.some.inj (replay.symm.trans h)
    exact ok
  · intro h
    cases Option.some.inj (ok.replay.symm.trans h.replay)
    exact replay

end JsProof.Test262.AsyncGenEnter
