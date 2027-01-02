import FlowClassGeneratorBrand

/-! Read the original lastIndex only after the matcher allocation.
    Even transfer of zero performs Set on the fresh receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def offset (i j : ObjectId) : Plan Unit :=
  (test (fun sc => Flow.OrdinaryAccess.get (handler sc) i (key "lastIndex") (.object i) 3)
    (Objects.Value.primitive (.number .posZero))).bind fun _ =>
  let n := ArraySearch.toLength (ArraySearch.truncate .posZero)
  (expectTrue (decide (n = 0))).bind fun _ =>
  test (fun sc => Flow.OrdinaryAccess.set (handler sc) j (key "lastIndex")
    (.primitive (.number .posZero)) (.object j) 3) true

theorem copied {p c} (ok : Cloned p s g c) :
    Runs machine (offset (original g).1 c.id) c.realm () c.realm :=
  .bind (accepted ((Flow.OrdinaryAccess.get_iff (handles _) ..).mpr
    (Objects.get_iff.mp ok.previous)))
    (.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true ok.offset,rfl⟩)
      (accepted ((Flow.OrdinaryAccess.set_iff (handles _) ..).mpr (Objects.set_iff.mp ok.assigned))))

def construct (i : ObjectId) (g : Bool) : Plan ObjectId :=
  (allocate (flags g)).bind fun j =>
  (expectTrue (decide (j ≠ i))).bind fun _ =>
  (offset i j).bind fun _ => .done j

theorem allocated {a : ObjectId × Realm} (ok : Allocated r g a) :
    Runs machine (allocate (flags g)) r a.1 a.2 := by
  rw [Flow.Linear.runs_iff,allocate_effect,← ok.1]

theorem constructed {p c} (ok : Cloned p s g c) :
    Runs machine (construct (original g).1 g) (original g).2 c.id c.realm :=
  .bind (allocated ok.matcher) (.bind ((Confirms.test ..).run.mpr
    ⟨decide_eq_true ok.separate,rfl⟩) (.bind (copied ok) .done))

end JsProof.Test262.RegExpIterator.CloneFlow
