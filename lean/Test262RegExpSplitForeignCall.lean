import Test262RegExpSplitForeignCreate

/-! Ordinary construction uses the generated function's [[Realm]].
Its body writes the captured global, then evaluates a fresh literal
with the other realm's RegExp prototype. The construction arguments
are unused by this parameterless function body. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitForeign
open Objects
open ConstructorRealm (create_iff protoKey instanceObject)
open StringScripts (World State getter)
open RegExpMatchReject (put written)
open RegExpMatchAll (Matcher)
open RegExpSplitCapture (matcher)
open PrimitiveHome (key)

def literal : Object := {StringFlags.literal with prototype := some bRegExp}

def execute (c : Code) (h : World) (self : ObjectId) : Option (Outcome State Matcher) := do
  let g ← h.node bGlobal
  if g.own (key c.name) = some (.fresh (.primitive .null)) then
    let t ← put h bGlobal (key c.name) (.object self)
    let (i,u) := t.allocate literal
    return (.normal (matcher c.result i),u)
  else none

def Executed (c : Code) (h : World) (self : ObjectId) (m : Matcher) (u : World) :=
  ∃ g t i, h.node bGlobal = some g ∧ g.own (key c.name) = some (.fresh (.primitive .null)) ∧
    Objects.Set getter h bGlobal (key c.name) (.object self) (.object bGlobal) 3 (.normal true,t) ∧
    t.allocate literal = (i,u) ∧ t.node i = none ∧ u.node i = some literal ∧ m = matcher c.result i

theorem executed (ok : execute c h self = some (.normal m,u)) : Executed c h self m u := by
  obtain ⟨g,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next own =>
    obtain ⟨t,set,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨g,t,_,found,own,written set,rfl,t.allocate_fresh literal,t.node_allocate literal,rfl⟩
  next => cases rest

def Closure.construct (f : Closure) : RegExpMatch.Construct := fun h selected _ _ =>
  if selected = f.fn then
    Outcome.after (ConstructorRealm.create (library f.fn) f.fn h)
      fun self t => execute f.code t self
  else none

def Constructed (f : Closure) (h : World) (selected : ObjectId) (m : Matcher) (u : World) :=
  selected = f.fn ∧ ∃ self t,
    ConstructorRealm.Created (library f.fn) f.fn h (.normal self,t) ∧
    Executed f.code t self m u

theorem constructed {f : Closure} (ok : f.construct h selected i flags = some (.normal m,u)) :
    Constructed f h selected m u := by
  rw [Closure.construct] at ok
  split at ok
  next same =>
    rw [Outcome.after] at ok
    obtain ⟨⟨c,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError | throwValue => cases rest
    | normal self => exact ⟨same,self,t,create_iff.mp made,executed rest⟩
  next => cases ok

theorem foreign_default (fn : ObjectId)
    (found : Get getter h fn protoKey (.object fn) 3 (.normal (.primitive v),t)) :
    let (self,u) := t.allocate (instanceObject bObject)
    ConstructorRealm.Created (library fn) fn h (.normal self,u) ∧
    u.node self = some (instanceObject bObject) ∧ bObject ≠ 0 := by
  have access := ConstructorRealm.realm_default (op := library fn)
    (fallback := ConstructorRealm.Realm.objectPrototype) found (by intro j bad;cases bad) (slot fn)
  exact ⟨.normal (ConstructorRealm.read_iff.mp access)
    ⟨_,_,rfl,t.allocate_fresh (instanceObject bObject),t.node_allocate (instanceObject bObject),rfl⟩,
    t.node_allocate (instanceObject bObject),distinct.2.1⟩

def execOps : RegExpUnit.Ops State := {RegExpSteps.ops with arrayPrototype := bArray}

def Closure.ops (f : Closure) (i : ObjectId) (p : RegExpParts.Literal) : RegExpSplit.Ops State :=
  ⟨RegExpMatch.operations {slots := [(i,p.parsed.flags)]} (some f.fn) f.construct,
   fun m => RegExpCore.dispatch execOps (RegExpSplitCapture.code f.code.result m) bExec,
   1,RegExpParts.budget,512⟩

end JsProof.Test262.RegExpSplitForeign
