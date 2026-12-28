import Test262IteratorStreamRead
import ObjectIteratorSeries

/-!
Only primitive values can escape these generator bodies. The
bounded for loop has no observable computation between yields. Its
expansion uses the same binary64 comparisons and ++ or -- as each
resumption. Infinite generators keep a live counter instead.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

open Iteration.Series (ask)
open Compound.ArithmeticNumber (sum)
open IteratorTrace (result sequence)

def continues (up : Bool) (current bound : Number) : Bool :=
  if up then current.lt bound else current.ge bound

def progress (up : Bool) (current : Number) :=
  sum current (if up then .ofNat 1 else (Number.ofNat 1).negate)

def loop (up : Bool) (bound : Number) : Nat → Number → Option (List Datum)
  | 0,_ => none
  | n+1,v => do
    if continues up v bound then
      let w ← progress up v
      return (.number v)::(← loop up bound n w)
    else return []

inductive Yields (up : Bool) (bound : Number) : Number → List Datum → Prop where
  | endAt (stopped : continues up v bound = false) : Yields up bound v []
  | emit (test : continues up v bound = true) (update : progress up v = some w)
      (next : Yields up bound w xs) : Yields up bound v (.number v::xs)

theorem loop_sound {up bound n v xs} (ok : loop up bound n v = some xs) :
    Yields up bound v xs := by
  induction n generalizing v xs with
  | zero => cases ok
  | succ n ih =>
    rw [loop] at ok
    cases test : continues up v bound with
    | false =>
      rw [test] at ok
      cases ok
      exact .endAt test
    | true =>
      rw [test] at ok
      obtain ⟨w,hit,rest⟩ := unpack ok
      obtain ⟨ys,ran,eq⟩ := unpack rest
      cases eq
      exact .emit test hit (ih ran)

theorem Yields.exact {up bound v xs} (ok : Yields up bound v xs) {budget}
    (enough : xs.length < budget) : loop up bound budget v = some xs := by
  induction ok generalizing budget with
  | endAt test =>
    cases budget with
    | zero => cases enough
    | succ => rw [loop,test];rfl
  | emit test update _ ih =>
    cases budget with
    | zero => cases enough
    | succ =>
      rw [loop,test]
      exact repack update (repack (ih (Nat.lt_of_succ_lt_succ enough)) rfl)

def series (h : Memory) (i : ObjectId) (q : Request) (xs : List Datum) : Response :=
  let (v,rest) := ask xs q
  result (sequence h i rest) (v.map Value.primitive |>.getD .undef) v.isNone

theorem requested (h : Memory) (i : ObjectId) (q : Request) (xs : List Datum) :
    let out := series h i q xs
    let decision := ask xs q
    (data out.2).sequences.lookup i = some decision.2 ∧
      ∃ k, out.1 = .normal (.object k) ∧
        IteratorResult.Created (sequence h i decision.2) root
          ((decision.1.map Value.primitive).getD .undef) decision.1.isNone k out.2 := by
  refine ⟨?_,_,rfl,IteratorResult.created _ _ _ _⟩
  change ((i,(ask xs q).2)::(data h).sequences).lookup i = _
  have same : (i == i) = true := Nat.beq_refl i
  rw [List.lookup_cons,same]

def running (h : Memory) (i : ObjectId) (q : Request) (xs : List Datum) : Response :=
  match q,xs with
  | .leave,_ | .next,[] => series h i .leave []
  | .next,[.number n] =>
    match progress true n with
    | some m => result (sequence h i [.number m]) (.primitive (.number n)) false
    | none => stuck h
  | _,_ => stuck h

theorem running_closed (h i xs) :
    (data (running h i .leave xs).2).sequences.lookup i = some [] :=
  (requested h i .leave []).1

theorem running_next {x y} (h i) (valid : progress true x = some y) :
    running h i .next [.number x] =
      result (sequence h i [.number y]) (.primitive (.number x)) false := by
  rw [running,valid]

def transient : Source → Option (List Datum × Bool)
  | .yields xs => some (xs,false)
  | .loop up start bound => do
    let ys ← loop up (.ofNat bound) 36 (.ofNat start)
    return (ys,false)
  | .forever start => some ([.number (.ofNat start)],true)
end JsProof.Test262.IteratorStream
