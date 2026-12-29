import Test262IteratorZipRowsObserve

/-!
A successful program entails a read of each individual result and
a successful path of the corresponding consumer. For a final next(),
run it against the heap left by all preceding descriptor probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


def finish (s : Snapshot) : Bool :=
  match s.pending with
  | none => !(data s.heap).invalid
  | some r =>
    match direct {r with heap := s.heap} with
    | some (none,t) => !(data t.heap).invalid
    | _ => false

def confirm : List Check → Snapshot → Bool
  | [],s => finish s
  | c::cs,s =>
    match inspect s c with
    | none => false
    | some t => confirm cs {s with heap := t}

inductive Confirmed : List Check → Snapshot → Prop where
  | endOf (pending : s.pending = none) (valid : (data s.heap).invalid = false) :
      Confirmed [] s
  | done (pending : s.pending = some r)
      (run : direct {r with heap := s.heap} = some (none,t))
      (valid : (data t.heap).invalid = false) : Confirmed [] s
  | observed (ok : inspect s c = some t) (rest : Confirmed cs {s with heap := t}) :
      Confirmed (c::cs) s

private theorem valid {b : Bool} (ok : (!b) = true) : b = false := by
  cases b <;> first | rfl | contradiction

theorem confirmed {s cs} (ok : confirm cs s = true) : Confirmed cs s := by
  induction cs generalizing s with
  | nil =>
    rw [confirm,finish] at ok
    split at ok
    · exact .endOf (by assumption) (valid ok)
    · split at ok
      · exact .done (by assumption) (by assumption) (valid ok)
      · contradiction
  | cons c cs ih =>
    rw [confirm] at ok
    split at ok
    · contradiction
    · exact .observed (by assumption) (ih ok)

inductive Pulled (finish : Bool) : Nat → Ready → Snapshot → Prop where
  | nil : Pulled finish 0 r ⟨r.heap,r.source,[],if finish then some r else none⟩
  | cons (step : direct r = some (some i,t))
      (tail : Pulled finish n t s) : Pulled finish (n+1) r {s with rows := i::s.rows}

theorem pulled {n r s done} (ok : pulls done n r = some s) : Pulled done n r s := by
  induction n generalizing r s with
  | zero => cases ok; exact .nil
  | succ n ih =>
    obtain ⟨⟨id,t⟩,step,ok⟩ := unpack ok
    cases id with
    | none => cases ok
    | some i =>
      obtain ⟨snap,tail,eq⟩ := unpack ok
      cases eq
      exact .cons step (ih tail)

inductive Driven (r : Ready) : Control → Snapshot → Prop where
  | idle : Driven r .create ⟨r.heap,r.source,[],none⟩
  | from (ran : Observed r s) : Driven r .collect s
  | next (ran : Pulled exhaust n r s) : Driven r (.next n exhaust) s

theorem driven {r c s} (ok : drive r c = some s) : Driven r c s := by
  cases c with
  | create => cases ok;exact .idle
  | collect => exact .from (collected ok)
  | next _ _ => exact .next (pulled ok)

def group : Check → Nat
  | .plain .. => 2
  | .trace .. | .keys .. | .values .. | .allKeys .. => 1
  | _ => 0

def family (p : Program) : Nat :=
  if p.checks.any (fun c => group c == 2) then 2
  else if p.checks.any (fun c => group c == 1) then 1
  else 0

def verify (helpers : Nat) (p : Program) : Bool :=
  decide (family p = helpers) &&
  match start p.input with
  | none => false
  | some r =>
    match drive r p.drive with
    | none => false
    | some s => confirm p.checks s

def Passed (helpers : Nat) (p : Program) : Prop :=
  family p = helpers ∧ IteratorDraft.Installed (IteratorZip.method p.input.keyed) ∧
    ∃ r s, start p.input = some r ∧ Driven r p.drive s ∧ Confirmed p.checks s

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨same,ok⟩ := ok
  refine ⟨of_decide_eq_true same,IteratorDraft.installed _,?_⟩
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · exact ⟨_,_,by assumption,driven (by assumption),confirmed ok⟩

end JsProof.Test262.IteratorZipRows
