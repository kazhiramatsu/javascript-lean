import Test262StringReplaceCoerceMember

/-! ToPrimitive uses the string hint. The second method is inherited
Object.prototype.valueOf and returns the same unboxed ordinary object.
The trace records the two method entries and is inaccessible to code. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceCoerce
open Objects
open Values (Number Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (numberProto objectId numbers Frame)

open StringScripts (callable)

def note (s : String) (h : World) : World :=
  {h with extra.ticks := s :: h.extra.ticks}

def call (i : ObjectId) (b : Return) (h : World) (f self : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if f = .object (i+1) then
    guard (decide (self = .object i ∧ args = []))
    guard (decide (h.node (i+1) = some (functionNode (i+1) "toString" 0)))
    let (j,t) := construct b (note "toString" h)
    return (.normal (.object j),t)
  if self = .object i ∧ f = .object 2 then
    guard args.isEmpty
    guard (StringScripts.user h 2).isNone
    return ← StringScripts.call (note "valueOf" h) f self args
  StringScripts.call h f self args

def methods (i : ObjectId) (b : Return) : Strings.Ops State :=
  {operations with
    conversion.callable := fun h f => decide (f = .object (i+1)) || callable h f
    conversion.call := call i b}

theorem first (b : Return) {h : World} (held : h.node (i+1) = some (functionNode (i+1) "toString" 0)) :
    (methods i b).conversion.callable h (.object (i+1)) = true ∧
    ∃ j t, (methods i b).conversion.call h (.object (i+1)) (.object i) [] =
      some (.normal (.object j),t) ∧ Constructed (note "toString" h) b j t := by
  change (decide (Objects.Value.object (i+1) = .object (i+1)) || _) = true ∧
    ∃ j t, call i b h (.object (i+1)) (.object i) [] = _ ∧ _
  refine ⟨by rw [decide_eq_true rfl];rfl,_,_,?_,constructed b _⟩
  have ok : (guard (decide (h.node (i+1) = some (functionNode (i+1) "toString" 0))) :
      Option Unit) = some () := by rw [decide_eq_true held];rfl
  have good : (guard (decide (Objects.Value.object i = .object i ∧
      ([] : List Objects.Value) = [])) : Option Unit) = some () :=
    by rw [decide_eq_true (And.intro rfl rfl)];rfl
  rw [call,ite_eq_left rfl,good,ok]
  rfl

theorem second (b : Return) (safe : i+1 ≠ 2) (old : StringScripts.user h 2 = none) :
    (methods i b).conversion.call h (.object 2) (.object i) [] =
      some (.normal (.object i),note "valueOf" h) := by
  have ne : Objects.Value.object 2 ≠ .object (i+1) := by
    intro eq
    exact safe (Objects.Value.object.inj eq).symm
  change call _ _ _ _ _ _ = _
  rw [call,ite_eq_right ne,ite_eq_left (And.intro rfl rfl),old]
  have still : StringScripts.user (note "valueOf" h) 2 = none := old
  change StringScripts.call (note "valueOf" h) (.object 2) (.object i) [] = _
  rw [StringScripts.call,still]
  rfl

end JsProof.Test262.StringReplaceCoerce
