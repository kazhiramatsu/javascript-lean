import Test262ClassEntryStrict
import ObjectSuperStore
import ObjectTag

/-!
Instance methods and explicit constructors refer to the prototype home object. A super assignment starts at Object.prototype and creates a data property on the actual receiver. The constructor's inherited toString call also receives that instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassEntry
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn str ascii hidden)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Write

def slot := key "a"
def id := key "makeBugs"
def name := key "dontDoThis"
def rootProto := FunctionNew.root.put (key "toString") (.data (.object 6) true false true)
def begin := ((initial.setNode 0 rootProto).allocate (fn 1 "toString" 0)).2
def declared := root.put slot (varProperty .undef)
def shell := fresh origin "A" 0 (begin.setNode global declared)
def prepared := (shell.allocate (fn 1 "dontDoThis" 0)).2
def prototype := (proto (some 0) 8).put name (.data (.object 9) true false true)
def ready := prepared.setNode 7 prototype
def realm : GeneratorMeta.World :=
  {helpers := .plain,heap := ready,slots := [(8,.ctor),(9,.method)]}

def self := Objects.Value.object 10
def object : Object := {prototype := some 7}
def born := (ready.allocate object).2
def loaded := born.setNode global (declared.put slot (varProperty self))
def completed (v : V) := loaded.setNode 10 (object.put id (.fresh v))

def hooks : Compound.Property.Hooks Unit where
  realm := ⟨0,fun _ => none,fun h _ _ => h⟩
  calls := deny
  toKey := fun _ _ => none

def ops : Tagging.Operations Unit where
  realm := hooks.realm
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k receiver := Objects.get deny h i k receiver h.nodes.length

def call (h : Store) (method receiver : V) : Option (Outcome Unit V) := do
  guard (method = .object 6)
  Tagging.run ops h receiver

def term (v : V) : Compound.Property.Expression Unit := fun h => some (.normal v,h)
def body : FunctionNew.Base.Body Unit := fun i h => do
  let out ← SuperRef.call hooks 7 (term (.object i)) (term (str "toString")) call h
  pure (out.map (fun _ => .undef))

def Construction (strict : Bool) :=
  GlobalVar.Introduced global strict begin slot (begin.setNode global declared) ∧
  (∃ e, TargetSuper.lexically strict declared [("A",8)] = some e ∧
    e.read (.script strict) (key "A") = some (.object 8)) ∧
  realm.typeof (.object 8) = "function" ∧
  Properties.Applied (proto (some 0) 8) name {value := some (.object 9), writable := some true, enumerable := some false, configurable := some true} prototype ∧
  FunctionNew.Base.Constructed deny body 0 8 ready.nodes.length ready (.normal self,born) ∧
  SuperRef.resolve 7 (term self) (term (str "toString")) born =
    some (.normal ⟨.object 0,str "toString",self⟩,born) ∧
  Get deny born 0 (key "toString") self 1 (.normal (.object 6),born) ∧
  Tagging.Describes ops born self (.normal (str "[object Object]"),born) ∧
  Get deny born 10 Tagging.tagKey self 3 (.normal .undef,born) ∧
  GlobalVar.Placed global deny strict born slot self loaded ∧
  read loaded slot self ∧ Get deny loaded 10 name self 2 (.normal (.object 9),loaded)

theorem constructed (strict : Bool) : Construction strict :=
  ⟨GlobalVar.introduced rfl _,⟨_,rfl,rfl⟩,rfl,Properties.define_iff.mp rfl,
    FunctionNew.Base.construct_iff.mp rfl,rfl,get_iff.mpr rfl,Tagging.sound rfl,
    get_iff.mpr rfl,GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def action (v : V) := SuperRef.assignment hooks true 7 (term self) (term (str "makeBugs")) (term v)

def Effect (v : V) :=
  SuperRef.resolve 7 (term self) (term (str "makeBugs")) loaded =
    some (.normal ⟨.object 0,str "makeBugs",self⟩,loaded) ∧
  Assignment.Executes (action v) loaded (.normal v,completed v) ∧
  Set deny loaded 0 id v self loaded.nodes.length (.normal true,completed v) ∧
  (completed v).node 0 = some rootProto ∧ (completed v).node 7 = some prototype ∧
  rootProto.own id = none ∧ prototype.own id = none ∧
  (completed v).node 10 = some (object.put id (.fresh v)) ∧
  Get deny (completed v) 10 id self 1 (.normal v,completed v)

theorem effect (v : V) : Effect v :=
  ⟨rfl,Assignment.run_iff.mp rfl,set_iff.mpr rfl,rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩

end Write

end JsProof.Test262.ClassEntry
