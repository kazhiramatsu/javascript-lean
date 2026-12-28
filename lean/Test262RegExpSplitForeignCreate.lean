import Test262RegExpSplitForeignBody

/-! The constructor that compiles the source is other.Function.
Allocate the function and its own prototype in that realm, then
perform the user's separate write to the new function's prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitForeign
open Objects
open Values (Datum Text)
open StringScripts (World proto getter)
open ConstructorRealm (protoKey)
open RegExpMatch (resolve Resolved resolved)
open RegExpMatchReject (put written)
open PrimitiveHome (key)

def allocate (h : World) (p : ObjectId) : ObjectId × World :=
  let f := proto p [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true),
    (key "name",.data (.primitive (.text (Assignments.ascii "anonymous"))) false false true)]
  let (fn,t) := h.allocate f
  let (i,u) := t.allocate (proto bObject [(SpeciesConstructor.ctorKey,BoxedBrand.link fn)])
  (fn,u.setNode fn (f.put protoKey (.data (.object i) true false false)))

inductive Override where
  | primitive (d : Datum)
  | object (other : Bool)
  deriving Lean.ToExpr

def Override.value : Override → Objects.Value
  | .primitive d => .primitive d
  | .object other => .object (if other then bObject else 0)

def Override.path : Override → List RegExpMatch.Lookup
  | .primitive _ => []
  | .object other => objectPath other

structure Input where
  shared : String
  text : Text
  replacement : Override
  deriving Lean.ToExpr

structure Closure where
  fn : ObjectId
  code : Code

def create (x : Input) : Option (Closure × World) := do
  let t ← put initial bGlobal (key x.shared) (.primitive .null)
  if resolve t functionPath then
    let code ← compile x.text
    if code.name = x.shared then
      let (.normal p,u) ← ConstructorRealm.read (library bFunctionCtor) bFunctionCtor
        ConstructorRealm.Realm.functionPrototype t | none
      let (fn,v) := allocate u p
      if resolve v x.replacement.path then
        return (⟨fn,code⟩,← put v fn protoKey x.replacement.value)
      else none
    else none
  else none

def Created (x : Input) (f : Closure) (w : World) :=
  Resolved initial hostPath ∧ ∃ t p u v,
    Objects.Set getter initial bGlobal (key x.shared) (.primitive .null) (.object bGlobal) 3
      (.normal true,t) ∧ Resolved t functionPath ∧ Compiled x.text f.code ∧ f.code.name = x.shared ∧
    ConstructorRealm.Read (library bFunctionCtor) bFunctionCtor
      ConstructorRealm.Realm.functionPrototype t (.normal p,u) ∧
    allocate u p = (f.fn,v) ∧ u.node f.fn = none ∧
    Resolved v x.replacement.path ∧ Objects.Set getter v f.fn protoKey x.replacement.value
      (.object f.fn) 3 (.normal true,w)

theorem created (ok : create x = some (f,w)) : Created x f w := by
  rw [create] at ok
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next path =>
    obtain ⟨code,parsed,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next same =>
      obtain ⟨⟨v,u⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
      cases v with
      | typeError | throwValue => cases rest
      | normal p =>
        dsimp only at rest
        split at rest
        next replaced =>
          obtain ⟨z,wrote,done⟩ := Assign.bind_some_iff.mp rest
          cases done
          have free : u.node (allocate u p).1 = none := by
            change u.node u.nodes.length = none
            exact u.allocate_fresh {}
          exact ⟨installed.1,t,p,u,_,written first,resolved path,compiled parsed,same,
            ConstructorRealm.read_iff.mp read,rfl,free,resolved replaced,written wrote⟩
        next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.RegExpSplitForeign
