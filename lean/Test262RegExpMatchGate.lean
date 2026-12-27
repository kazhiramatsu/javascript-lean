import Test262RegExpMatchRealm

/-! Repeated TypeError probes may replace the receiver, its constructor
or its constructor's @@species between calls. The Script retains a
single holder and all writes must succeed before the catch begins. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchReject
open Objects
open StringScripts (World getter proto)
open RegExpMatch (literal literalId initial method loan)
open SpeciesConstructor (ctorKey)
open StringMatchIterator (species)

inductive Gate where
  | borrowed
  | constructor
  | species
  deriving Lean.ToExpr

def receiver := (literal []).2

def holder : ObjectId := 47

def put (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) : Option World := do
  let (.normal true,t) ← Objects.set getter h i k v (.object i) 3 | none
  return t

theorem written (ok : put h i k v = some t) :
    Objects.Set getter h i k v (.object i) 3 (.normal true,t) := by
  obtain ⟨⟨c,u⟩,set,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next _ eq => cases eq;cases rest;exact set_iff.mpr set
  next => cases rest

def begin : Gate → Option World
  | .borrowed => some initial.heap
  | .constructor => some receiver.heap
  | .species => put (receiver.heap.allocate (proto 0)).2 literalId ctorKey (.object holder)

inductive Began : Gate → World → Prop where
  | borrowed : Began .borrowed initial.heap
  | constructor : Began .constructor receiver.heap
  | species : (receiver.heap.allocate (proto 0)).1 = holder → receiver.heap.node holder = none →
      Objects.Set getter (receiver.heap.allocate (proto 0)).2 literalId ctorKey
        (.object holder) (.object literalId) 3 (.normal true,t) → Began .species t

theorem began (ok : begin gate = some h) : Began gate h := by
  cases gate with
  | borrowed => cases ok;exact .borrowed
  | constructor => cases ok;exact .constructor
  | species => exact .species rfl (receiver.heap.allocate_fresh (proto 0)) (written ok)

def speciesKey := RegExpMatch.symbol "species" Symbols.Constant.species.id

def Gate.prepare (h : World) : Gate → Bool
  | .species => RegExpMatch.resolve h speciesKey
  | _ => true

def Gate.before : Gate → List RegExpMatch.Lookup
  | .species => speciesKey
  | _ => []

theorem prepared (ok : Gate.prepare h g = true) : RegExpMatch.Resolved h g.before := by
  cases g with
  | borrowed | constructor => exact .nil
  | species => exact RegExpMatch.resolved ok

def assign (h : World) (v : Objects.Value) : Gate → Option World
  | .borrowed => some h
  | .constructor => put h literalId ctorKey v
  | .species => put h holder species v

inductive Assigned (h : World) (v : Objects.Value) : Gate → World → Prop where
  | borrowed : Assigned h v .borrowed h
  | constructor : Objects.Set getter h literalId ctorKey v (.object literalId) 3
      (.normal true,t) → Assigned h v .constructor t
  | species : Objects.Set getter h holder species v (.object holder) 3
      (.normal true,t) → Assigned h v .species t

theorem assigned (ok : assign h v g = some t) : Assigned h v g t := by
  cases g with
  | borrowed => cases ok;exact .borrowed
  | constructor => exact .constructor (written ok)
  | species => exact .species (written ok)

def Gate.target (v : Objects.Value) : Gate → Objects.Value
  | .borrowed => v
  | _ => .object literalId

def Gate.lookup : Gate → List RegExpMatch.Lookup
  | .borrowed => loan
  | _ => method literalId

def Gate.scope : Gate → StringFlags.Scope
  | .borrowed => initial.scope
  | _ => receiver.scope

end JsProof.Test262.RegExpMatchReject
