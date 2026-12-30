import Test262TemporalFractionalDigitsVariable

/-!
Each lexical name denotes a separately allocated Temporal object.
Pushing a new constructor result or an options object preserves all
earlier receivers, even if two have identical internal fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

inductive Line where
  | make (name : String) (init : Input)
  | call (name : String) (q : Query)
  deriving Lean.ToExpr

structure Program where
  family : Family
  steps : List Line
  deriving Lean.ToExpr

abbrev Names := List (String × Payload)

def lookup (name : String) : Names → Option Payload
  | [] => none
  | (key,v)::xs => if key = name then some v else lookup name xs

def walk (f : Family) (names : Names) (prev : Option Text) : List Line → Bool
  | [] => true
  | .make name input :: rest =>
    decide (input.family = f) && (lookup name names).isNone &&
      input.evaluate.any (fun v => walk f ((name,v)::names) prev rest)
  | .call name q :: rest =>
    (lookup name names).any (fun v => q.test v &&
      (store prev q).any (fun next => walk f names next rest))

def check (p : Program) := walk p.family [] none p.steps

abbrev Address := String → ObjectId

def addName (a : Address) (name : String) (i : ObjectId) : Address :=
  fun x => if name = x then i else a x

def Known (a : Address) (strict : Bool) (r : Realm) (f : Family) (w : World S) (names : Names) :=
  ∀ name v, lookup name names = some v → v.family = f ∧
    TemporalBuiltin.Bound strict name (a name) ∧ Saved r w v (a name)

variable {S : Type} {r : Realm} {w t : World S} {f : Family} {strict : Bool} {names : Names} {a : Address}

theorem Known.keep (k : Known a strict r f w names) (h : w.extendsHeap t) : Known a strict r f t names := by
  intro name v hit
  obtain ⟨family,bound,saved⟩ := k name v hit
  exact ⟨family,bound,saved.keep h⟩

theorem Known.add (k : Known a strict r f w names) {name v i}
    (family : v.family = f) (bound : TemporalBuiltin.Bound strict name i)
    (saved : Saved r w v i) : Known (addName a name i) strict r f w ((name,v)::names) := by
  intro x u hit
  rw [lookup] at hit
  split at hit
  · rename_i eq
    cases hit
    subst x
    rw [addName,ite_eq_left rfl]
    exact ⟨family,bound,saved⟩
  · rename_i ne
    rw [addName,ite_eq_right ne]
    exact k x u hit

structure Created (strict : Bool) (r : Realm) (w : World S) (name : String)
    (input : Input) (v : Payload) (i : ObjectId) (t : World S) : Prop where
  source : input.Valid v
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor input.family.name)
  evaluated : w.create r.prototype v = some (i,t)
  created : w.Created r.prototype v i t
  initialized : TemporalBuiltin.Bound strict name i
  saved : Saved r t v i

theorem create (strict : Bool) (name : String) {input : Input} {v : Payload}
    (live : Live r (site input.family) w) (ok : input.evaluate = some v) :
    ∃ i t, Created strict r w name input v i t ∧ w.extendsHeap t := by
  have args := TemporalConstruct.valid ok
  obtain ⟨i,u,created,fresh⟩ := World.created w r.prototype args.2.2.2
  exact ⟨i,u,⟨args,TemporalBuiltin.resolved strict (.ctor live.first),created,fresh,
    TemporalBuiltin.bound _ _ _,⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩⟩,
    fresh.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalFractionalDigits
