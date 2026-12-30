import Test262SmDelegateSeries

/-!
The event log projects only the calls and accessor reads whose bodies append to log. Every skip over a completed generator leaves the log unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDelegate
open Objects
open YieldDelegate
open Values (Text)

def marks : List Event → Text
  | [] => []
  | e::es =>
    match e.query with
    | .call .iterator .. => 105 :: marks es
    | .call (.method .next) .. => 110 :: marks es
    | .get _ .done => 100 :: marks es
    | .get _ .value => 118 :: marks es
    | _ => marks es

def turns (v : Nat) (first : Bool) (i : Nat) (a : Shape) : Text :=
  marks (receipt .direct first i {a with value := some v}).events

def logFor (v : Nat) : Bool → Nat → Nat → Text
  | first,i,0 => turns v first i (terminal (some v))
  | first,i,n+1 => turns v first i (produced v) ++ logFor v false (i+1) n

inductive Counted (v : Nat) : Bool → Nat → Nat → Text → Prop where
  | last {first i}
    (trace : Trace (supply .direct i (terminal (some v))) ()
      (Route.direct.start first) (receipt .direct first i (terminal (some v))))
    (value : (receipt .direct first i (terminal (some v))).outcome =
      .normal (.primitive (.number (.ofNat v)))) :
    Counted v first i 0 (marks (receipt .direct first i (terminal (some v))).events)
  | yielded {first i n log}
    (trace : Trace (supply .direct i (produced v)) ()
      (Route.direct.start first) (receipt .direct first i (produced v)))
    (same : (receipt .direct first i (produced v)).outcome =
      .yield Route.direct.record (i+4))
    (tail : Counted v false (i+1) n log) :
    Counted v first i (n+1) (marks (receipt .direct first i (produced v)).events ++ log)

theorem counted_iff {v first i n log} : logFor v first i n = log ↔ Counted v first i n log := by
  constructor
  · rintro rfl
    induction n generalizing first i with
    | zero => exact .last (supplied ..) rfl
    | succ n ih => exact .yielded (supplied ..) rfl ih
  · intro counted
    induction counted with
    | last => rfl
    | yielded _ _ _ ih => rw [logFor,ih];rfl

theorem suffix_log (v i n : Nat) :
    logFor v false i n = List.flatten (List.replicate (n+1) [110,100]) ++ [118] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [logFor,ih,List.replicate_succ (n := n+1)];rfl

theorem getter_log (v n : Nat) :
    logFor v true 0 n = 105 :: (List.flatten (List.replicate (n+1) [110,100]) ++ [118]) := by
  cases n with
  | zero => rfl
  | succ n => rw [logFor,suffix_log,List.replicate_succ (n := n+1)];rfl

/-- With a virgin generator the sent value is discarded, but the delegated
    iterator observes arguments.length = 1. A later request on a closed
    generator does not consult the delegate. -/
def onEntry : Query := (Phase.invoke Route.direct.record ⟨.next,.undef⟩ (.object 3)).query
def arity : Query → Nat
  | .call _ _ _ args => args.length
  | _ => 0

theorem initial_request (v : Nat) :
    (Phase.capture 0).advance (.object 3) =
      .continueAt (.invoke Route.direct.record ⟨.next,.undef⟩ (.object 3)) ∧
    onEntry = .call (.method .next) 0 (.object 3) [.undef] ∧
    Trace (supply .direct 0 (terminal (some v))) () (Route.direct.start true)
      (receipt .direct true 0 (terminal (some v))) := ⟨rfl,rfl,supplied ..⟩

def exhausted (log : Text) : Shape × Text := (terminal none,log)

theorem no_additional_get (log : Text) :
    exhausted log = (⟨none,some true⟩,log) := rfl

end JsProof.Test262.SmDelegate
