import Test262JSONForwardEffects

/-! Post-call observations preserve object identity. A field expected
to equal the replacement must be the same reference, even for two
literals with identical contents. Own-key assertions also exclude
every symbol key. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONForwardClaims
open Objects
open Values (Text)
open GeneratorMeta (V num)
open JSONForwardEffects (State Input)
open JSONForwardWrite (read read_get)

inductive Want where
  | number (n : Nat)
  | input
  deriving Repr, Lean.ToExpr

def Want.pick (arg : Input) : Want → Option V
  | .number n => some (num n)
  | .input => arg

inductive Claim where
  | pending (n : Nat)
  | own (names : List Text)
  | field (k : Key) (value : Want)
  | array (values : List Want)
  deriving Repr, Lean.ToExpr

def slot (s : State) (arg : Input) (i : ObjectId) (k : Key) (wanted : Want) : Bool :=
  (wanted.pick arg).any fun v => decide (read s i k = some v)

def Slot (s : State) (arg : Input) (i : ObjectId) (k : Key) (wanted : Want) :=
  ∃ v, wanted.pick arg = some v ∧
    Get JSONReviver.noGetters s i k (.object i) s.nodes.length (.normal v,s)

theorem at_slot {s arg i k wanted} (ok : slot s arg i k wanted = true) : Slot s arg i k wanted := by
  unfold slot at ok
  cases pick : wanted.pick arg with
  | none => rw [pick] at ok; cases ok
  | some v =>
    rw [pick] at ok
    exact ⟨v,pick,read_get (of_decide_eq_true ok)⟩

def elements (s : State) (arg : Input) (i : ObjectId) : Nat → List Want → Bool
  | _,[] => true
  | index,x::xs => slot s arg i (Assign.indexKey index) x && elements s arg i (index+1) xs

inductive ValuesAt (s : State) (arg : Input) (i : ObjectId) : Nat → List Want → Prop where
  | nil : ValuesAt s arg i n []
  | cons : Slot s arg i (Assign.indexKey n) x →
      ValuesAt s arg i (n+1) xs → ValuesAt s arg i n (x::xs)

theorem compared {s arg i n xs} (ok : elements s arg i n xs = true) : ValuesAt s arg i n xs := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (at_slot first) (ih rest)

def test (s : State) (arg : Input) : V → Claim → Bool
  | _,.pending n => decide (s.extra.pending.length = n)
  | .object i,.own keys => (s.node i).any fun o => decide (o.ownKeys = keys.map Key.string)
  | .object i,.field k wanted => slot s arg i k wanted
  | .object i,.array xs =>
    slot s arg i Assign.lengthKey (.number xs.length) && elements s arg i 0 xs
  | _,_ => false

inductive Saw (s : State) (arg : Input) : V → Claim → Prop where
  | pending : s.extra.pending.length = n → Saw s arg v (.pending n)
  | own : s.node i = some o → o.ownKeys = keys.map Key.string → Saw s arg (.object i) (.own keys)
  | field : Slot s arg i k x → Saw s arg (.object i) (.field k x)
  | array : Slot s arg i Assign.lengthKey (.number xs.length) →
      ValuesAt s arg i 0 xs → Saw s arg (.object i) (.array xs)

theorem observed {s arg v q} (ok : test s arg v q = true) : Saw s arg v q := by
  cases q with
  | pending n => exact .pending (of_decide_eq_true ok)
  | own keys =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      rw [test] at ok
      cases obj : s.node i with
      | none => rw [obj] at ok; cases ok
      | some o => rw [obj] at ok; exact .own obj (of_decide_eq_true ok)
  | field k x =>
    cases v with
    | primitive | symbol => cases ok
    | object i => exact .field (at_slot ok)
  | array xs =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨size,items⟩ := Bool.and_eq_true_iff.mp ok
      exact .array (at_slot size) (compared items)

end JsProof.Test262.JSONForwardClaims
