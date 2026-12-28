import Test262TemporalTypesSamples

/-!
Check the constructor of the fresh exception object in the calling realm.
The two error kinds must have distinct constructors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

structure TypeErrorInfo where
  proto : ObjectId
  ctor : ObjectId

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo}

def typed (r : Realm) (e : TypeErrorInfo) : Realm :=
  {r with rangeProto := e.proto, rangeCtor := e.ctor}

inductive Fault where
  | type | range
  deriving DecidableEq, Repr, Lean.ToExpr

def errors (r : Realm) (e : TypeErrorInfo) : Fault → Realm
  | .type => typed r e
  | .range => r

structure Global (r : Realm) (e : TypeErrorInfo) (s : Site) (w : World S) : Prop where
  site : Live r s w
  typeError : TemporalBuiltin.ValueSlot w.heap e.proto "constructor" e.ctor
  distinct : e.ctor ≠ r.rangeCtor

theorem Global.preserved (g : Global r e s w) (pres : w.extendsHeap t) : Global r e s t :=
  ⟨g.site.preserved pres,TemporalBrand.keeps pres g.typeError,g.distinct⟩

theorem Global.select (g : Global r e s w) (f : Fault) : Live (errors r e f) s w := by
  cases f with
  | type => exact ⟨g.site.first,g.site.second,g.site.method,g.site.callable,g.typeError⟩
  | range => exact g.site

abbrev Caught (r : Realm) (e : TypeErrorInfo) (w t : World S) (f : Fault) :=
  TemporalInvalid.Caught (errors r e f) w t

theorem caught (g : Global r e s w) (f : Fault) : ∃ t, Caught r e w t f ∧ w.extendsHeap t :=
  TemporalInvalid.caught (g.select f)

open TemporalInvalid.Example in
theorem possible (s : Site) : ∃ r e, ∃ w : World Unit, Global r e s w := by
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state ((world s).push (box "constructor" 9) none) {} none
  refine ⟨realm,⟨8,9⟩,_,(live s).preserved (World.append pres later),?_,by decide⟩
  exact ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩

end JsProof.Test262.TemporalTypes
