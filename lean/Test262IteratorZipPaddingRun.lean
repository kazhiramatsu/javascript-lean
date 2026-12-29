import Test262IteratorZipProxyRun

/-!
The nested loops construct fresh, non-escaping inputs. Array.fill
reuses the very same source object in every slot. Its @@iterator
still creates a new cursor for every lane. Object.fromEntries uses
distinct non-index ASCII keys.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipPadding
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipProxy (Memory initial dense literal proxy custom expect Opened opened)

structure Padding where
  label : Text
  method : Text
  advance : Text
  close : Text
  first : List Text
  repeated : Text
  shorter : Text
  boundary : List Text
  deriving Repr, Lean.ToExpr

inductive Body where
  | array (p : Padding)
  | record (s : Text)
  deriving Repr, Lean.ToExpr

structure Program where
  last : Nat
  extra : Nat
  body : Body
  deriving Repr, Lean.ToExpr

abbrev Pair := Nat × Nat

def Body.keyed : Body → Bool
  | .array _ => false
  | .record _ => true

def options (h : Memory) (pad : ObjectId) : ObjectId × Memory :=
  h.allocate {root with properties := [
    (Zip.modeKey,.fresh (str "longest")),(Zip.paddingKey,.fresh (.object pad))]}

def absent : Option Memory := do
  let (empty,t) ← dense initial []
  let (noIterator,t) := t.allocate root
  let (options,t) := options t noIterator
  expect false true empty (.object options) t

def before : Body → Bool
  | .array _ => absent.isSome
  | .record _ => true

def arrays (p : Padding) (n k : Nat) : Option (ObjectId × ObjectId × Memory) := do
  let (empty,h) ← dense initial []
  let (iterables,h) ← dense h (List.replicate n (.object empty))
  let (elements,h) ← dense h (List.replicate k (num 0))
  let (padding,h) ← custom h elements p.label (some p.method) p.advance (some p.close)
  return (iterables,padding,h)

def keys (s : Text) (n : Nat) : List Text := (s.take n).map (fun c => [c])

def entries (h : Memory) (s : Text) (n : Nat) (v : V) : Option (ObjectId × Memory) := do
  guard (n ≤ s.length)
  let obj ← Zip.fields ((keys s n).map Key.string) (List.replicate n v) root
  return h.allocate obj

def named (s : Text) (n k : Nat) : Option (ObjectId × ObjectId × Memory) := do
  guard (s.all (fun c => 97 ≤ c && c ≤ 122))
  guard (s.eraseDups.length = s.length)
  let (empty,h) ← dense initial []
  let (iterables,h) ← entries h s n (.object empty)
  let (target,h) ← entries h s k .undef
  let (padding,h) := proxy h target .raw
  return (iterables,padding,h)

def prepare (n k : Nat) : Body → Option (ObjectId × ObjectId × Memory)
  | .array p => arrays p n k
  | .record s => named s n k

def expected (n k : Nat) : Body → List Text
  | .array p => p.first ++ List.replicate (Nat.min n k) p.repeated ++
      (if n > k then [p.shorter] else p.boundary)
  | .record s => keys s n

def run (body : Body) (n k : Nat) : Option Memory := do
  let (i,p,t) ← prepare n k body
  let (opts,t) := options t p
  expect body.keyed false i (.object opts) t

def check (p : Program) (pair : Pair) : Bool :=
  match run p.body pair.1 pair.2 with
  | none => false
  | some t => decide (t.extra.log.reverse = expected pair.1 pair.2 p.body)

def Matches (body : Body) (n k : Nat) : Prop :=
  ∃ i pad s opt t u, prepare n k body = some (i,pad,s) ∧ options s pad = (opt,t) ∧
    Opened body.keyed false i (.object opt) t u ∧ u.extra.log.reverse = expected n k body

theorem checked {p n k} (ok : check p (n,k) = true) : Matches p.body n k := by
  rw [check] at ok
  split at ok
  · contradiction
  next t ran =>
    obtain ⟨⟨i,pad,h⟩,prep,ran⟩ := unpack ran
    exact ⟨i,pad,h,_,_,t,prep,rfl,opened ran,of_decide_eq_true ok⟩

theorem invalid_padding {p} (ok : before (.array p) = true) :
    ∃ i h pad t opt s u, dense initial [] = some (i,h) ∧ h.allocate root = (pad,t) ∧
      options t pad = (opt,s) ∧ Opened false true i (.object opt) s u := by
  rw [before] at ok
  cases ran : absent with
  | none => rw [ran] at ok; cases ok
  | some u =>
    obtain ⟨⟨i,h⟩,prep,ran⟩ := unpack ran
    exact ⟨i,h,_,_,_,_,u,prep,rfl,rfl,opened ran⟩

end JsProof.Test262.IteratorZipPadding
