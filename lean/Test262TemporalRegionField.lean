import Test262TemporalRegionRun

/-!
The realm provides an inherited getter. Brand checking uses the
original receiver. The string returned is read from the new name slot,
including for aliases whose primary identifier differs from the input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

variable {S : Type} {w t : World S} {r : Realm} {e : Aux}
  {x y : Text} {h : Clock} {i : ObjectId}

def field (ns : Names) (t : World S) (i : ObjectId) : Option V := do
  let some (.zonedUTC _) := t.internal i | none
  return text (← ns i)

def Accessed (r : Realm) (t : World S) (i : ObjectId) (name : Text) (ns : Names) :=
  (∀ call : Calls S, call (r.getter .zone) (.object i) [] t.heap =
    (.normal (text name),t.heap) →
    Get call t.heap i (key "timeZoneId") (.object i) 2 (.normal (text name),t.heap)) ∧
  enter t.slots (.require .zonedDateTime) (.object i) [] t.heap
    (fun j _ heap => (field ns t j).map (fun result => (.normal result,heap))) =
      some (.normal (text name),t.heap)

def Read (r : Realm) (h : Clock) (y : Text) (w : World S) (i : ObjectId) (t : World S) :=
  ∀ ns, Accessed r t i y (put ns i (payload h y w.heap.nodes.length .zonedDateTime) y)

theorem accessor (live : Live r e .zonedDateTime t)
    (made : Made h r .zonedDateTime x y w i t) : Read r h y w i t := by
  intro ns
  obtain ⟨_,_,node,slot,brand,_⟩ := made.2.2.1
  constructor
  · intro call dispatch
    obtain ⟨_,parent,own⟩ := live.now.fields .zone (by decide)
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← dispatch]
    exact Objects.Read.getter
  · change t.slots i .zonedDateTime = true at brand
    rw [accepted brand]
    let next := put ns i (payload h y w.heap.nodes.length .zonedDateTime) y
    have stored : next i = some y := by
      unfold next put
      rw [ite_eq_left rfl];rfl
    have value : field next t i = some (text y) := by
      rw [field,slot]
      dsimp only [payload]
      rw [stored];rfl
    change Option.map _ (field next t i) = _
    rw [value]
    rfl

/-- Timestamp and prototype are independent of the time zone spelling.
The region's own getter above must be used to read the name. -/
theorem shape (s : Bool) (live : Live r e .zonedDateTime t)
    (made : Made h r .zonedDateTime x y w i t) :
    TemporalNow.Claim.Holds s r .zonedDateTime t i false (.instanceOf .zonedDateTime) ∧
    TemporalNow.ReadField r .zonedDateTime t i .calendar := by
  have stamp : Now.Obtained w r.proto .zonedDateTime (h.now w.heap.nodes.length) i t :=
    ⟨made.2.1,made.2.2.1⟩
  have hit := stamp.member
  exact ⟨⟨(live.now.read s).2.2,hit,(Lineage.contains_iff hit).mp rfl⟩,
    TemporalNow.field live.now stamp (by decide)⟩

end JsProof.Test262.TemporalRegion
