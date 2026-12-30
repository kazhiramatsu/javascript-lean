import Test262TemporalRelationsOrigin

/-!
The constructor, its static from method and either compare or equals
are resolved on one realm. Supply a concrete realization for both
the static and prototype lookup cases.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

structure Home (r : Realm) (s : Signature) (w : World S) : Prop where
  method : Live r s.site w
  construct : r.calls r.ctor = true
  fromText : ∃ j, TemporalBuiltin.ValueSlot w.heap r.ctor "from" j ∧ r.calls j = true

theorem Home.more (live : Home r s w) (ext : w.extendsHeap t) : Home r s t := by
  obtain ⟨j,read,fn⟩ := live.fromText
  exact ⟨live.method.preserved ext,live.construct,j,TemporalBrand.keeps ext read,fn⟩

namespace Initial
open TemporalInvalid.Example (box)

def realm : Realm := { TemporalInvalid.Example.realm with
  calls := fun i => i == 3 || i == 5 || i == 7 || i == 8 }

def ctor (s : Signature) :=
  (TemporalInvalid.Example.ctor s.site).put (key "from") (.data (.object 8) true false true)

def world (s : Signature) : World Unit :=
  ⟨⟨[box s.family.name 3,{}, {},ctor s,box s.site.op.name 5,{},box "constructor" 7,{},{}],()⟩,
   fun _ => none,0⟩

theorem possible (s : Signature) : Home realm s (world s) := by
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,rfl,8,⟨ctor s,rfl,Object.own_put _ _ _⟩,rfl⟩
  · rcases s with ⟨f,_|_⟩ <;> rfl
  · rcases s with ⟨f,_|_⟩
    · exact ⟨ctor _,rfl,rfl⟩
    · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩

end Initial

inductive Invoked (strict : Bool) (r : Realm) (f : Family) (w : World S) : Source → Prop
  | ctor {xs : List Literal} :
      TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor f.name) →
      r.calls r.ctor = true → Invoked strict r f w (.ctor xs)
  | fromText {j : ObjectId} {value : Text} :
      TemporalBuiltin.Resolved strict w.heap r.root j (.method f.name false "from") →
      r.calls j = true → Invoked strict r f w (.fromText value)

theorem invoked (strict : Bool) (live : Home r s w) (src : Source) :
    Invoked strict r s.family w src := by
  cases src with
  | ctor xs => exact .ctor (TemporalBuiltin.resolved strict (.ctor live.method.first)) live.construct
  | fromText value =>
    obtain ⟨j,read,fn⟩ := live.fromText
    exact .fromText (TemporalBuiltin.resolved strict (.method live.method.first read)) fn

end JsProof.Test262.TemporalRelations
