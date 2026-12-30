import Test262RegExpPairKeysList

/-! A let binding is initialized once. Each subsequent assignment
creates a new match, obtains its indices and replaces the old cell.
Every following assertion resolves that binding afresh. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)


def write (first : Bool) (e : Env) (name : String) (i : ObjectId) :=
  if first then e.initialize (key name) (.object i)
  else RegExpSequence.put e name (.object i)

inductive Written (e : Env) (name : String) (i : ObjectId) (t : Env) : Bool → Prop where
  | first : (∀ strict, RegExpGroupView.Bound strict e name i t) → Written e name i t true
  | later : (∀ strict, e.assign (.script strict) (key name) (.object i) = some t) →
      Written e name i t false

theorem written (ok : write first e name i = some t) : Written e name i t first := by
  cases first with
  | true => exact .first (fun strict => RegExpGroupView.bound strict ok)
  | false => exact .later (RegExpSequence.assigned ok)

def repeated (name : String) : List Request → Bool → Env → World → Option World
  | [],_,_,h => some h
  | r::rs,first,e,h => do
    let (i,u) ← indices r.expr h
    let next ← write first e name i
    let w ← inspectAll (.localRef next name i) r.checks u
    repeated name rs false next w

inductive Repeated (name : String) : List Request → Bool → Env → World → World → Prop where
  | nil : Repeated name [] first e h h
  | cons : Indexed r.expr h i u → Written e name i next first →
      InspectedAll (.localRef next name i) r.checks u w →
      Repeated name rs false next w t → Repeated name (r::rs) first e h t

theorem repeated_ok (ok : repeated name rs first e h = some t) :
    Repeated name rs first e h t := by
  induction rs generalizing first e h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    rw [repeated] at ok
    obtain ⟨⟨i,u⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨next,put,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨w,check,done⟩ := Assign.bind_some_iff.mp more
    exact .cons (indexed hit) (written put) (seen check) (ih done)

end JsProof.Test262.RegExpPairKeys
