import Test262TemporalRelativeCalendarScope

/-!
An explicit realm resolves Duration operations and the two independent constructors at the same root. In particular the prototype accessor is not an initialized instance.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeCalendar
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo Global)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Bound Call)
open TemporalWrong (Library Blank Prototype Make Sample Row)
open GeneratorMeta (V key ascii)
open Like (Target)
variable {S : Type} {w t v z : World S} {i j k fn g : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V}

namespace Example
open TemporalInvalid.Example (box ctor)

theorem plain (s : Site) : Library (world s) realm .date 12 14 := by
  exact ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨root,rfl,rfl⟩,⟨TemporalBuiltin.Example.owner 13,rfl,rfl⟩,
    blank s 12 13 rfl,getter s 13 14 .date rfl rfl rfl,rfl,rfl⟩

theorem zoned (s : Site) : Library (world s) realm .zonedDateTime 15 17 := by
  exact ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨root,rfl,rfl⟩,⟨TemporalBuiltin.Example.owner 16,rfl,rfl⟩,
    blank s 15 16 rfl,getter s 16 17 .zonedDateTime rfl rfl rfl,rfl,rfl⟩

theorem errors (m : Method) : Global realm ⟨8,9⟩ m.site (world m.site) := by
  refine ⟨⟨?_,?_,?_,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩
  · cases m <;> exact ⟨root,rfl,rfl⟩
  · cases m <;> exact ⟨ctor _,rfl,rfl⟩
  · cases m with
    | compare => exact ⟨ctor _,rfl,rfl⟩
    | round | total => exact ⟨box _ _,rfl,rfl⟩

theorem scope (a : Action) : Scope realm ⟨8,9⟩ 11 a (world a.method.site) := by
  have live := errors a.method
  have clean := (plain a.method.site).clean
  exact ⟨⟨⟨live.site,⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,
    fun _ => rfl⟩⟩,clean,rfl⟩,live⟩,⟨_,_,plain _⟩,⟨_,_,zoned _⟩⟩

end Example

end JsProof.Test262.TemporalRelativeCalendar
