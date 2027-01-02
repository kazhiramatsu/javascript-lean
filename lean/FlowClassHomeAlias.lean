import FlowClassHomeLookup

/-! Resolve String.prototype, the selected method, Function.prototype.call and the error constructor by distinct realm identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def getId (base : ObjectId) (name : String) (id : ObjectId) (depth := 1) :=
  lookup base name (.object base) id depth

theorem read_effect {name} (ok : StringHome.Read h i name j f) :
    effect (getId i name j f) h = some ((),h) :=
  Flow.Linear.runs_iff.mp (lookup_iff.mpr (ok quiet))

def link (r : Ref) : Code Unit :=
  (getId (offset r.origin) "String" (offset r.origin+1)).bind fun _ =>
  (getId (offset r.origin+1) "prototype" (proto r.origin)).bind fun _ =>
  (getId (proto r.origin) r.member.name r.id).bind fun _ =>
  (getId r.id "call" (offset r.origin+6) 2).bind fun _ =>
    getId (offset r.origin) "TypeError" (error r.origin)

theorem linked_effect (ready : Linked h r) : effect (link r) h = some ((),h) := by
  rw [link,sequence,read_effect ready.binding]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,read_effect ready.prototype]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,read_effect ready.method]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,read_effect ready.call]
  exact read_effect ready.typeError

end JsProof.Test262.StringMethod.HomeFlow
