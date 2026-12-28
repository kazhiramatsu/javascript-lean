import Test262IteratorLocateScalars

/-!
A let binding can occur after growth. Bind in source order, reject
duplicates and reject a reference before its initializer. Bind the
actual numeric argument to MayNeedBigInt rather than interpreting a
suffix of the source name. The typed scalar family is chosen later.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)
open JsProof.Test262.Compound.ArithmeticNumber (quotient)

abbrev Env := List (String × Nat)
abbrev Steps := List (Action Query)

def lookup (x : String) : Env → Option Nat
  | [] => none
  | (y,n)::more => if x = y then some n else lookup x more

def resolve (env : Env) (raw : Raw) : Option Query := do
  match raw.call with
  | .join v => return ⟨raw.view,.join v⟩
  | .search method none start d => return ⟨raw.view,.search method none start d⟩
  | .search method (some x) start d =>
    let n ← lookup x env
    return ⟨raw.view,.search method (some n) start d⟩

def singleton (i v : Nat) : Action Query := .mutate (.fill ⟨i,some 1,.constant v⟩)

def pairs : Nat → Steps
  | 0 => []
  | i+1 => pairs i ++ [singleton i (i/2)]

inductive PairWrites : Nat → Steps → Prop where
  | done : PairWrites 0 []
  | next : PairWrites i prev →
      quotient (.ofNat i) (.ofNat 2) = some x → TryInteger.Floor x (.ofNat n) →
      PairWrites (i+1) (prev ++ [singleton i n])

theorem pair_writes {n : Nat} (ok : n ≤ 8) : PairWrites n (pairs n) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    obtain ⟨x,divide,rounded⟩ := first_eight (k:=n) ok
    exact .next (ih (Nat.le_of_lt ok)) divide rounded

def link (env : Env) : List Piece → Option Steps
  | .command x :: rest => do
    match x with
    | .change m => return .mutate m :: (← link env rest)
    | .paired n =>
      guard (decide (n ≤ 8))
      return pairs n ++ (← link env rest)
    | .bind k n =>
      guard (decide (lookup k env = none))
      link ((k,n)::env) rest
    | .observe raw =>
      let q ← resolve env raw
      return .observe q :: (← link env rest)
  | [.close] => some []
  | _ => none

inductive Linked : Env → List Piece → Steps → Prop where
  | finish : Linked env [.close] []
  | change : Linked env more tail →
      Linked env (.command (.change m)::more) (.mutate m::tail)
  | paired : PairWrites n writes → Linked env more tail →
      Linked env (.command (.paired n)::more) (writes ++ tail)
  | declare : lookup k env = none → Linked ((k,n)::env) more tail →
      Linked env (.command (.bind k n)::more) tail
  | query : resolve env raw = some q → Linked env more tail →
      Linked env (.command (.observe raw)::more) (.observe q::tail)

variable {env : Env} {xs : List Piece} {ys : Steps} {p : Script}

theorem linked (ok : link env xs = some ys) : Linked env xs ys := by
  induction xs generalizing env ys with
  | nil => cases ok
  | cons x rest ih =>
    cases x with
    | setup => cases ok
    | close =>
      cases rest with
      | nil => cases ok;exact .finish
      | cons => cases ok
    | command cmd =>
      cases cmd with
      | change m =>
        obtain ⟨_,tail,eq⟩ := unpack ok
        cases eq
        exact .change (ih tail)
      | paired n =>
        obtain ⟨_,checked,rest⟩ := unpack ok
        obtain ⟨_,tail,eq⟩ := unpack rest
        cases eq
        exact .paired (pair_writes (of_decide_eq_true (guarded checked))) (ih tail)
      | bind k n =>
        obtain ⟨_,checked,tail⟩ := unpack ok
        exact .declare (of_decide_eq_true (guarded checked)) (ih tail)
      | observe raw =>
        obtain ⟨q,hit,rest⟩ := unpack ok
        obtain ⟨_,tail,eq⟩ := unpack rest
        cases eq
        exact .query hit (ih tail)

def grouped : List Piece → Option Script
  | .setup s :: rest => do
    let actions ← link [] rest
    guard (actions.any IteratorStable.Action.isObservation)
    return ⟨s,actions⟩
  | _ => none

theorem grouped_sound (ok : grouped xs = some p) :
    ∃ rest, xs = .setup p.setup :: rest ∧ Linked [] rest p.actions := by
  cases xs with
  | nil => cases ok
  | cons x rest =>
    cases x with
    | setup s =>
      obtain ⟨_,hit,check⟩ := unpack ok
      obtain ⟨_,_,eq⟩ := unpack check
      cases eq
      exact ⟨rest,rfl,linked hit⟩
    | _ => cases ok

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 512 t)
end JsProof.Test262.IteratorLocate
