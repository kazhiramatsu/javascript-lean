import Test262RegExpResultProbeDefine

/-! The probed object may be the match result, its indices array,
or the groups dictionary reached through either. Save the selected
base at its true identity before observing a groups alias. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (Child child accessed Bound bound)

def root (d : Bool) (i : ObjectId) (h : World) :=
  if d then child h i RegExpIndices.key else some i

inductive Root (i : ObjectId) (h : World) : Bool → ObjectId → Prop where
  | matchResult : Root i h false i
  | indices : Child h i RegExpIndices.key j → Root i h true j

theorem rooted (ok : root d i h = some j) : Root i h d j := by
  cases d with
  | false => exact Option.some.inj ok ▸ Root.matchResult
  | true => exact .indices (accessed ok)

structure Destination where
  name : String
  indexed : Bool
  alias : Option String
  deriving Lean.ToExpr

def Destination.names (d : Destination) := d.name :: d.alias.toList

def save (e : Env) (h : World) (d : Destination) (i : ObjectId) :
    Option (ObjectId × Env) := do
  let j ← root d.indexed i h
  let u ← e.initialize (key d.name) (.object j)
  match d.alias with
  | none => return (j,u)
  | some name =>
    let g ← RegExpShadow.ref j h
    let t ← u.initialize (key name) (.object g)
    return (g,t)

inductive Alias (e : Env) (h : World) (j : ObjectId) :
    Option String → ObjectId → Env → Prop where
  | none : Alias e h j none j e
  | some : RegExpShadow.Group j g h → (∀ strict, Bound strict e name g t) →
      Alias e h j (some name) g t

def Saved (e : Env) (h : World) (d : Destination) (i k : ObjectId) (t : Env) :=
  ∃ j u, Root i h d.indexed j ∧ (∀ strict, Bound strict e d.name j u) ∧
    Alias u h j d.alias k t

theorem saved (ok : save e h d i = some (k,t)) : Saved e h d i k t := by
  obtain ⟨j,rootObj,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,init,last⟩ := Assign.bind_some_iff.mp more
  refine ⟨j,u,rooted rootObj,fun strict => bound strict init,?_⟩
  cases alias : d.alias with
  | none => rw [alias] at last;cases last;exact .none
  | some name =>
    rw [alias] at last
    obtain ⟨g,ref,more⟩ := Assign.bind_some_iff.mp last
    obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact .some (RegExpShadow.reference ref) (fun strict => bound strict hit)

end JsProof.Test262.RegExpResultProbe
