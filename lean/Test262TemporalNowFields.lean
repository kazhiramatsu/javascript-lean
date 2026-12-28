import Test262TemporalNowRealm

/-!
The accessor is inherited. The native part checks the original receiver
and reads its slot. Looking up calendarId never reads the host clock.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

def Field.project : Field → Payload → Option V
  | .calendar,.date _ | .calendar,.dateTime .. | .calendar,.zonedUTC _ => some (str "iso8601")
  | .zone,.zonedUTC _ => some (str "UTC")
  | _,_ => none

def Field.result : Field → V
  | .calendar => str "iso8601"
  | .zone => str "UTC"

variable {S : Type} {r : Realm} {k : Now.Kind} {w t : World S} {x : Sample k} {i : ObjectId}
  {a : Field}

theorem project (enabled : a.enabled k = true) (s : Sample k) :
    a.project (payload k s) = some a.result := by
  cases a <;> cases k <;> first | rfl | cases enabled

def native (a : Field) (w : World S) (j : ObjectId) (_ : List V)
    (heap : Heap S) : Option (Outcome S V) := do
  let data ← w.internal j
  let value ← a.project data
  return (.normal value,heap)

def ReadField (r : Realm) (k : Now.Kind) (t : World S) (i : ObjectId) (a : Field) :=
  (∀ call : Calls S, call (r.getter a) (.object i) [] t.heap = (.normal a.result,t.heap) →
    Get call t.heap i (key a.name) (.object i) 2 (.normal a.result,t.heap)) ∧
  enter t.slots (.require k.family) (.object i) [] t.heap (native a t) =
    some (.normal a.result,t.heap)

theorem field (live : Live r k t) (created : Obtained w r.proto k x i t)
    (ok : a.enabled k = true) : ReadField r k t i a := by
  obtain ⟨_,_,_,slot,brand,_⟩ := created.2
  constructor
  · intro call eq
    obtain ⟨_,parent,own⟩ := live.fields a ok
    refine ⟨_,Search.parent created.prototype rfl rfl (.own parent own),?_⟩
    rw [← eq]
    exact Objects.Read.getter
  · rw [(facts k x).1] at brand
    rw [accepted brand,native,slot]
    dsimp only [Bind.bind,Option.bind]
    rw [project ok]
    rfl

theorem sameZone (calls : IntrinsicType.Callability) :
    IntrinsicType.typeOf calls Field.zone.result = str "string" := rfl

end JsProof.Test262.TemporalNow
