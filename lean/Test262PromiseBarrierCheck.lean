import Test262PromiseBarrierGateTrace

/-!
Observation language of the two harness modes. Arrays of records have one status and exactly its own associated value or reason. An aggregate carries an own dense errors array. The external count and ordered sequence are projections of the effect log of a custom handler. Only top-level harness calls are counted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
inductive Payload where
  | direct (value : Atom)
  | array (values : List Atom)
  | settled (values : List Answer)
  | aggregate (errors : List Atom)
  | testError
  deriving Repr

inductive Channel where
  | direct
  | normalExit
  | aggregateThrow
  | afterReturn
  | resolveThrow
  deriving Repr

structure Receipt where
  channel : Channel
  reject : Bool
  payload : Payload
  deriving Repr

inductive Event where
  | enter
  | provide
  | read
  | iterator
  | next (index : Nat)
  | identity (index : Nat)
  | thenCall (index : Nat)
  | invoke (fn : Callback) (v : Atom)
  | done
  | deliver (receipt : Receipt)
  | failedResolve
  | returned
  deriving Repr

structure World where
  progress : Tape := {}
  cursor : Nat := 0
  localIndex : Option Nat := none
  saved : List (Key × Callback) := []
  first : Nat := 0
  second : Nat := 0
  received : List Receipt := []
  savedValues : Option Payload := none
  savedError : Option Payload := none
  assertions : Nat := 0
  events : List Event := []
  deriving Repr

def World.log (w : World) (event : Event) : World :=
  {w with events := event :: w.events}

def lookup (x : Key) : List (Key × Callback) → Option Callback
  | [] => none
  | (y,v) :: xs => if x = y then some v else lookup x xs

def World.get (w : World) (m : Method) : Ref → Option Callback
  | .saved x => lookup x w.saved
  | .current reject => w.localIndex.map (fun i => m.callback i reject)
  | .capability reject => some (.direct reject)

def atIndex {α : Type} : List α → Nat → Option α
  | [],_ => none
  | v :: _,0 => some v
  | _ :: vs,i+1 => atIndex vs i

inductive Dense where
  | atoms (xs : List Atom)
  | records (xs : List Answer)
  deriving Repr

def Payload.values : Payload → Option Dense
  | .array xs => some (.atoms xs)
  | .settled xs => some (.records xs)
  | _ => none

def Payload.errors : Payload → Option Dense
  | .aggregate xs => some (.atoms xs)
  | _ => none

def Dense.length : Dense → Nat
  | .atoms xs => xs.length
  | .records xs => xs.length

def World.read (w : World) (arg : Option Payload) : ArrayRef → Option Dense
  | .values => arg >>= Payload.values
  | .errors => arg >>= Payload.errors
  | .valuesArray => w.savedValues >>= Payload.values
  | .errorArray => w.savedError >>= Payload.errors

def ordered : List Receipt → Nat → Bool
  | [],_ => true
  | ⟨.direct,_,.direct (.number n)⟩ :: xs,i => n == i && ordered xs (i+1)
  | _,_ => false

def World.holds (w : World) (m : Method) (arg : Option Payload) : Observation → Bool
  | .count expected => w.received.length == expected
  | .called second expected => (if second then w.second else w.first) == expected
  | .same a b same =>
    match w.get m a,w.get m b with
    | some left,some right => decide (left = right) == same
    | _,_ => false
  | .length src n => (w.read arg src).any (fun xs => xs.length == n)
  | .array src => (w.read arg src).isSome
  | .index src i expected =>
    match w.read arg src with
    | some (.atoms xs) => decide (atIndex xs i = some expected)
    | _ => false
  | .settled src expected =>
    match w.read arg src with
    | some (.records xs) => decide (xs = expected)
    | _ => false
  | .aggregate =>
    match arg with
    | some (.aggregate _) => true
    | _ => false
  | .expectedError =>
    match arg with
    | some .testError => true
    | _ => false
  | .sequenceLength n => w.received.length == n
  | .sequence => ordered w.received.reverse 1

def World.verify (w : World) (m : Method) (arg : Option Payload)
    (checks : List Observation) : Option World :=
  if checks.all (w.holds m arg) then some {w with assertions := w.assertions + checks.length}
  else none

structure Verified (w : World) (m : Method) (arg : Option Payload)
    (checks : List Observation) (t : World) : Prop where
  holds : ∀ c, c ∈ checks → w.holds m arg c = true
  effect : t = {w with assertions := w.assertions + checks.length}

theorem all_checks {α : Type} {xs : List α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons y ys ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · intro h x m
      cases m with
      | head => exact h.1
      | tail _ mem => exact h.2 x mem
    · intro h
      exact ⟨h y (.head _),fun x m => h x (.tail _ m)⟩

theorem verify_iff {w t : World} {m : Method} {arg : Option Payload} {checks : List Observation} :
    w.verify m arg checks = some t ↔ Verified w m arg checks t := by
  constructor
  · intro h
    cases p : checks.all (w.holds m arg) with
    | false => simp [World.verify,p] at h
    | true =>
      simp [World.verify,p] at h
      exact ⟨all_checks.mp p,h.symm⟩
  · intro h
    have ok := (all_checks (xs := checks) (p := w.holds m arg)).mpr h.holds
    simp [World.verify,ok,h.effect]

end JsProof.Test262.PromiseBarrier
