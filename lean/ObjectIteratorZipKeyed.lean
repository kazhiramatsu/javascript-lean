import ObjectIteratorZipPadding
import ObjectKeys

/-!
Iterator.zipKeyed snapshots own keys once and rechecks the current
own descriptor before each value lookup. The optional padding object
receives Get only for keys actually retained. Exotic object hooks must
implement their own internal-method invariants.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

structure Access (S : Type) where
  ownKeys : Heap S → ObjectId → Option (Outcome S (List Key))
  own : Heap S → ObjectId → Key → Option (Outcome S (Option Descriptor))
  read : Heap S → ObjectId → Key → Option (Outcome S Value)

def ordinary (ops : Hooks S) : Access S where
  ownKeys h i := do return (.normal (← h.node i).ownKeys,h)
  own h i k := do return (.normal ((← h.node i).own k),h)
  read := property ops

def inner (ops : Hooks S) (sym : SymbolId) (v : Value) (h : Heap S) :
    Option (Outcome S (Option Record)) :=
  match v with
  | .primitive .undef => some (.normal none,h)
  | _ => (flattenable ops h sym v).map (Outcome.map some)

def consider (ops : Hooks S) (access : Access S) (sym : SymbolId)
    (src : ObjectId) (key : Key) (h : Heap S) : Option (Outcome S (Option Record)) := do
  let d ← access.own h src key
  d.bind fun desc t => do
    if desc.any Descriptor.enumerable then
      let got ← access.read t src key
      got.bind (inner ops sym)
    else some (.normal none,t)

abbrev Members := List (Key × Record)

def members (ops : Hooks S) (access : Access S) (sym : SymbolId) (src : ObjectId) :
    List Key → Members → Heap S → Option (Outcome S Members)
  | [],rs,h => some (.normal rs,h)
  | k::ks,rs,h => do
    let result ← consider ops access sym src k h
    let prepared ← protect ops (rs.map Prod.snd) result
    prepared.bind fun opt t =>
      match opt with
      | none => members ops access sym src ks rs t
      | some r => members ops access sym src ks (rs ++ [(k,r)]) t

def keyedPadding (access : Access S) (pad : ObjectId) :
    Members → Heap S → Option (Outcome S (List Lane))
  | [],h => some (.normal [],h)
  | (key,r)::rs,h => do
    let got ← access.read h pad key
    got.bind fun v t => do
      return (← keyedPadding access pad rs t).map (List.cons (fill r v))

def keyedLanes (ops : Hooks S) (access : Access S) (sym : SymbolId)
    (config : Config) (h : Heap S) : Option (Outcome S (List Key × List Lane)) := do
  let names ← access.ownKeys h config.source
  let group ← names.bind fun keys t => members ops access sym config.source keys [] t
  group.bind fun rs t => do
    let records := rs.map Prod.snd
    let padded ← match config.padding with
      | none => some (.normal (unpadded records),t)
      | some p => do protect ops records (← keyedPadding access p rs t)
    return Outcome.map (Prod.mk (rs.map Prod.fst)) padded

variable {ops : Hooks S} {access : Access S} {sym : SymbolId} {src : ObjectId}
  {key : Key} {h t u : Heap S} {desc : Option Descriptor}

theorem skip_nonEnumerable (got : access.own h src key = some (.normal desc,t))
    (skip : desc.any Descriptor.enumerable = false) :
    consider ops access sym src key h = some (.normal none,t) := by
  rw [consider,got]
  dsimp only [bind,Option.bind,Outcome.bind]
  rw [skip]
  rfl

theorem skip_undefined (got : access.own h src key = some (.normal desc,t))
    (read : desc.any Descriptor.enumerable = true)
    (absent : access.read t src key = some (.normal .undef,u)) :
    consider ops access sym src key h = some (.normal none,u) := by
  rw [consider,got]
  dsimp only [bind,Option.bind,Outcome.bind]
  rw [ite_eq_left read,absent]
  rfl

theorem accept_member {v r z} (got : access.own h src key = some (.normal desc,t))
    (read : desc.any Descriptor.enumerable = true)
    (value : access.read t src key = some (.normal v,u))
    (iter : Flattened ops u sym v (.normal r,z)) :
    consider ops access sym src key h = some (.normal (some r),z) := by
  rw [consider,got]
  dsimp only [bind,Option.bind,Outcome.bind]
  rw [ite_eq_left read,value]
  cases iter with
  | object a b =>
    change inner ops sym _ u = _
    rw [inner,flattenable_iff.mpr (.object a b)]
    rfl
    intro bad; cases bad

theorem keyed_failure {ks records err out}
    (bad : consider ops access sym src key h = some (abrupt err,t))
    (run : members ops access sym src (key::ks) records h = some out) :
    ∃ s, Unwound ops t (abrupt (A := Option Record) err) (records.map Prod.snd) (abrupt err,s) ∧
      out = (abrupt err,s) := by
  rw [members,bad] at run
  dsimp only [bind,Option.bind] at run
  cases guarded : protect ops (records.map Prod.snd) (abrupt (A := Option Record) err,t) with
  | none => rw [guarded] at run; cases run
  | some pair =>
    obtain ⟨status,s⟩ := pair
    obtain ⟨closed,original⟩ := protected_error guarded
    change status = abrupt err at original
    subst status
    rw [guarded] at run
    refine ⟨_,closed,?_⟩
    cases err <;> cases run <;> rfl

end JsProof.Objects.Iteration.Zip
