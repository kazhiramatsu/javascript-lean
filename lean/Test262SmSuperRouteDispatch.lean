import Test262SmSuperRouteProxy

/-!
Preserve the original parent even on proxy routes. Check the actual handler lookup before reducing to the proven forwarding equation. A selected trap contributes one argument-array allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Proxies
open SmSuperDispatch (Form)

open Objects.Iteration

def absent (h : Store) (i : Nat) (k : Key) :=
  match Indexed.read h i k with
  | some (.primitive .undef) => true
  | _ => false

theorem no_hook {h i k} (ok : absent h i (key k) = true)
    (p : Wrap) : p.method k h i = some (.normal none,h) := by
  have read : Indexed.read h i (key k) = some .undef := by
    unfold absent at ok
    cases found : Indexed.read h i (key k) with
    | none => rw [found] at ok;cases ok
    | some v =>
      rw [found] at ok
      cases v with
      | primitive d => cases d <;> cases ok;rfl
      | _ => cases ok
  unfold Wrap.method Forward.ordinaryLookup
  rw [get_iff.mp (Indexed.get_data read deny)];rfl

def gate (p : Wrap) (installed : Bool) (h : Store) (xs : List V) :=
  decide (p.target ≠ p.proxy) && decide (xs.length = 2) &&
    if installed then SmSuperSpread.method h p.owner (key "construct") p.trap
    else absent h p.owner (key "construct")

def forwardedHeap (installed : Bool) (h : Store) (xs : List V) :=
  if installed then (site h xs).2 else h

theorem dispatch {p installed h xs} (ok : gate p installed h xs = true) (e n) :
    result p e h xs n = direct e (forwardedHeap installed h xs) p.target xs n := by
  obtain ⟨pair,mode⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨diff,two⟩ := Bool.and_eq_true_iff.mp pair
  cases installed with
  | false => exact forwarded (of_decide_eq_true diff) (no_hook mode p) e xs n
  | true =>
    have method := SmSuperSpread.method_iff.mp mode
    have found : p.method "construct" h p.owner = some (.normal (some p.trap),h) := by
      unfold Wrap.method Forward.ordinaryLookup
      rw [get_iff.mp (Indexed.get_data method deny)]
      change some (Forward.methodValue (fun _ i => decide (i = p.trap)) h (.object p.trap)) = _
      rw [Forward.methodValue,decide_eq_true rfl];rfl
    exact trapped (of_decide_eq_true diff) found (of_decide_eq_true two) e n

inductive Route where
  | ordinary (id expectation : Nat)
  | via (id parent outer inner : Nat)
  | proxy (p : Wrap) (installed : Bool) (expectation : Nat)

def Route.parent : Route → Nat
  | .ordinary i _ | .via i .. => i
  | .proxy p .. => p.proxy

def Route.target : Route → Nat
  | .ordinary i _ | .via i .. => i
  | .proxy p .. => p.target

def Route.build : Route → Build
  | .ordinary _ e => plain e
  | .via _ p outer inner => intermediate outer inner p
  | .proxy p installed e => fun h _ xs n => do
    guard (gate p installed h xs)
    plain e (forwardedHeap installed h xs) p.target xs n

inductive Performed (h : Store) (xs : List V) (n i : Nat) (t : Store) : Route → Prop
  | ordinary : Built e h f xs n i t → Performed h xs n i t (.ordinary f e)
  | via : Through a b base h f xs n i t → Performed h xs n i t (.via f base a b)
  | proxy : gate p installed h xs = true →
    result p e h xs n = some (.normal i,t) →
    Performed h xs n i t (.proxy p installed e)

theorem build_iff {r : Route} {h xs n i t} :
    r.build h r.parent xs n = some (i,t) ↔ Performed h xs n i t r := by
  constructor
  · intro built
    cases r with
    | ordinary => exact .ordinary (plain_iff.mp built)
    | via => exact .via (through_iff.mp built)
    | proxy p installed e =>
      obtain ⟨_,g,hit⟩ := unpack built
      exact .proxy (guarded g) ((dispatch (guarded g) e n).trans (direct_iff.mpr (plain_iff.mp hit)))
  · intro ok
    cases ok with
    | ordinary call => exact plain_iff.mpr call
    | via call => exact through_iff.mpr call
    | proxy g got =>
      rw [dispatch g] at got
      refine repack (x:=()) ?_ (plain_iff.mpr (direct_iff.mp got))
      rw [g];rfl

def Route.function : Route → Nat
  | .via _ p .. => p
  | r => r.target

def Route.expected : Route → Nat
  | .ordinary _ e | .via _ _ _ e | .proxy _ _ e => e

theorem Performed.arguments {h xs n i t r} (ok : Performed h xs n i t r) :
    Validated r.expected (CallTarget.enter r.function n xs (some i)) := by
  cases ok with
  | ordinary ok => exact ok.post.1
  | via ok => exact ok.received.1
  | proxy g got =>
    rw [dispatch g] at got
    exact (direct_iff.mp got).post.1

end JsProof.Test262.SmSuperRoute
