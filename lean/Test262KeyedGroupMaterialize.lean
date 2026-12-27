import Test262KeyedGroupMethods
import ObjectKeyedVisit

/-!
Construct the result only after successful grouping. Each group gets
its own fresh dense array. Map groups append entries directly without
calling Map.prototype.set. Object groups define own data properties
on an object with a null prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)

def keyOf : V → Option Key
  | .symbol i => some (.symbol i)
  | .primitive (.text s) => some (.string s)
  | _ => none

def place (h : World) (id : ObjectId) (m : Mode) (k v : V) : Option World :=
  match m with
  | .collection => some h
  | .property => do ClassBuild.define h id (← keyOf k) (.fresh v)

def Placed (h : World) (id : ObjectId) (m : Mode) (k v : V) (t : World) :=
  match m with
  | .collection => t = h
  | .property => ∃ q, keyOf k = some q ∧ ClassDefinition.Defined h id q (.fresh v) t

def fill (id : ObjectId) (m : Mode) (h : World) : Rows → Option (Keyed.Table × World)
  | [] => some ([],h)
  | g::gs => do
    let (v,t) ← ObjectBox.literalArray h g.members
    let u ← place t id m g.key v
    let (xs,z) ← fill id m u gs
    return (some ⟨g.key,v⟩::xs,z)

inductive Filled (id : ObjectId) (m : Mode) :
    World → Rows → Keyed.Table → World → Prop
  | nil : Filled id m h [] [] h
  | cons : ObjectBox.literalArray h g.members = some (v,t) →
      Placed t id m g.key v u → Filled id m u gs xs z →
      Filled id m h (g::gs) (some ⟨g.key,v⟩::xs) z

def create (s : KeyedTable.State) : Mode → Option (V × KeyedTable.State)
  | .collection => KeyedTable.construct s (.direct .map) .omit
  | .property => some (KeyedTable.make s {})

def Created (s : KeyedTable.State) (m : Mode) (id : ObjectId) (t : KeyedTable.State) :=
  match m with
  | .collection => KeyedTable.Constructed s (.direct .map) .omit (.object id) t
  | .property => KeyedTable.make s {} = (Value.object id,t)

def populated (s : KeyedTable.State) (id : ObjectId) (xs : Keyed.Table) (m : Mode) :=
  match m with
  | .collection => s.save id .map xs
  | .property => s

structure Output where
  id : ObjectId
  env : KeyedTable.State

def materialize (m : Mode) (h : Memory) (gs : Rows) : Option Output := do
  let (.object id,s) ← create {heap := project h} m | none
  let (xs,t) ← fill id m s.heap gs
  return ⟨id,populated {s with heap := t} id xs m⟩

def Produced (m : Mode) (h : Memory) (gs : Rows) (o : Output) :=
  ∃ id s xs t, Created {heap := project h} m id s ∧ Filled id m s.heap gs xs t ∧
    o = ⟨id,populated {s with heap := t} id xs m⟩

variable {h t : World} {id : ObjectId} {k v : V} {m : Mode}
  {gs : Rows} {xs : Keyed.Table}

theorem keyOf_back (q : Key) : keyOf (Keyed.Groups.asValue q) = some q := by cases q <;> rfl

theorem placed (ok : place h id m k v = some t) : Placed h id m k v t := by
  cases m with
  | collection => cases ok;rfl
  | property =>
    obtain ⟨_,found,done⟩ := unpack ok
    exact ⟨_,found,ClassBuild.define_iff.mp done⟩

theorem filled (ok : fill id m h gs = some (xs,t)) : Filled id m h gs xs t := by
  induction gs generalizing h xs with
  | nil => cases ok;exact .nil
  | cons g gs ih =>
    obtain ⟨⟨_,_⟩,array,rest⟩ := unpack ok
    obtain ⟨_,step,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,tail,done⟩ := unpack rest
    cases done;exact .cons array (placed step) (ih tail)

theorem created {s z : KeyedTable.State} (ok : create s m = some (.object id,z)) :
    Created s m id z := by
  cases m with
  | collection => exact KeyedTable.construct_iff.mp ok
  | property => exact Option.some.inj ok

theorem produced {start : Memory} {o : Output} (ok : materialize m start gs = some o) :
    Produced m start gs o := by
  obtain ⟨⟨v,_⟩,made,rest⟩ := unpack ok
  cases v <;> try cases rest
  obtain ⟨⟨_,_⟩,items,done⟩ := unpack rest
  cases done
  exact ⟨_,_,_,_,created made,filled items,rfl⟩

theorem Filled.order (ok : Filled id m h gs xs t) :
    (Keyed.elements xs).map Keyed.Entry.key = gs.map Group.key := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

theorem Filled.absent (ok : Filled id m h gs xs t) (no : Keyed.Groups.lookup k gs = none) :
    Keyed.lookup k xs = none := by
  induction gs generalizing h xs with
  | nil => cases ok;rfl
  | cons g gs ih =>
    cases ok with | cons _ _ more =>
    rw [Keyed.Groups.lookup] at no
    by_cases eq : g.key = k
    · rw [ite_eq_left eq] at no;cases no
    · rw [ite_eq_right eq] at no
      rw [Keyed.lookup,ite_eq_right eq]
      exact ih more no

theorem Filled.valid (ok : Filled id .collection h gs xs t)
    (valid : Keyed.Groups.Valid .collection gs) (reg : Keyed.Registered) :
    Keyed.Valid reg .map xs := by
  induction ok with
  | nil => exact True.intro
  | cons _ _ rest ih =>
    refine ⟨⟨?_,fun no => by cases no⟩,rest.absent valid.2.2.1,ih valid.2.2.2⟩
    rw [Keyed.strong_key rfl]
    exact congrArg some valid.1
end JsProof.Test262.KeyedGroup
