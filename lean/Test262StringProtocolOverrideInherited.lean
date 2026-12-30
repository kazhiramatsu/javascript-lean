import Test262StringProtocolOverrideLiteral

/-! Preserve the order of the optional original-method save, the
counter reset, resolution of the assignment target, allocation of the
new closure, and the strict/sloppy compatible write. Restoration reads
the saved function identity from the live global binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringProtocolOverride
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpProtocol (Kind)
open StringFlags (prototype)

def property (k : RegExpProtocol.Kind) (i : ObjectId) : Lookup :=
  ⟨prototype,k.key,.object i⟩

def save (k : RegExpProtocol.Kind) (h : World) : Option String → Option World
  | none => some h
  | some name => do
    guard (resolve h (path k ++ [property k k.index]))
    place h name (.object k.index)

inductive Saved (k : RegExpProtocol.Kind) (h : World) : Option String → World → Prop where
  | skip : Saved k h none h
  | keep : Resolved h (path k ++ [property k k.index]) → Placed h name (.object k.index) t →
      Saved k h (some name) t

theorem saved (ok : save k h n = some t) : Saved k h n t := by
  cases n with
  | none => cases ok;exact .skip
  | some =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    exact .keep (resolved (GeneratorMeta.guarded a)) (placed b)

def assign (k : RegExpProtocol.Kind) (h : World) (i : ObjectId) : Option World := do
  let (.normal true,t) ← Objects.set getter h prototype k.key (.object i) (.object prototype) 3
    | none
  guard ((property k i).check t)
  return t

structure Assigned (k : RegExpProtocol.Kind) (h : World) (i : ObjectId) (t : World) : Prop where
  write : Objects.Set getter h prototype k.key (.object i) (.object prototype) 3 (.normal true,t)
  retained : (property k i).Read t

theorem assigned (ok : assign k h i = some t) : Assigned k h i t := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next _ eq =>
    cases eq
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    cases d
    exact ⟨Objects.set_iff.mpr a,Lookup.read (GeneratorMeta.guarded c)⟩
  next => cases b

def patch (p : Program) (x : Follow) (h : World) : Option (ObjectId × World) := do
  let t ← save p.kind h x.saved
  let u ← place t p.counter (number 0)
  guard (resolve u (path p.kind))
  let (i,r) := u.allocate fn
  return (i,← assign p.kind r i)

def Patched (p : Program) (x : Follow) (h : World) (i : ObjectId) (v : World) :=
  ∃ t u r, Saved p.kind h x.saved t ∧ Placed t p.counter (number 0) u ∧
    Resolved u (path p.kind) ∧ u.node i = none ∧ u.allocate fn = (i,r) ∧
    Assigned p.kind r i v

theorem patched (ok : patch p x h = some (i,v)) : Patched p x h i v := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,g,j⟩ := Assign.bind_some_iff.mp f
  cases j
  exact ⟨_,_,_,saved a,placed c,resolved (GeneratorMeta.guarded e),u.allocate_fresh fn,rfl,assigned g⟩

def restore (k : RegExpProtocol.Kind) (h : World) : Option String → Option World
  | none => some h
  | some name => do
    guard (resolve h (path k ++ [here name k.index]))
    assign k h k.index

inductive Restored (k : RegExpProtocol.Kind) (h : World) : Option String → World → Prop where
  | skip : Restored k h none h
  | store : Resolved h (path k ++ [here name k.index]) → Assigned k h k.index t →
      Restored k h (some name) t

theorem restored (ok : restore k h n = some t) : Restored k h n t := by
  cases n with
  | none => cases ok;exact .skip
  | some =>
    obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
    exact .store (resolved (GeneratorMeta.guarded a)) (assigned b)

end JsProof.Test262.StringProtocolOverride
