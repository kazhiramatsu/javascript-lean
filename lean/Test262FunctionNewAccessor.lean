import Test262FunctionNewRealm
import ObjectDelete

/-!
An inherited getter and setter on Object.prototype or Function.prototype. The helper performs a real trial write and restoration, followed by deletion. A finally block removes the latter accessor. Neither accessor is ever needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)

namespace Accessor

inductive Where | constructor | prototype
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev State := DescriptorScripts.State
abbrev Memory := DescriptorScripts.Store

def withBoth : Memory :=
  let a := (ordinary (base ({} : State)) "getFunc" 0).2
  let b := DescriptorScripts.bindName a "data" (str "data")
  (ordinary b "setFunc" 1).2

def Where.intrinsic : Where → ObjectId | .constructor => 0 | .prototype => 1
def Where.whereKey : Where → Objects.Key | .constructor => key "constructor" | .prototype => key "prototype"
def Where.target : Where → ObjectId | .constructor => 8 | .prototype => 9
def Where.field : Where → ObjectId | .constructor => 9 | .prototype => 8
def Where.deletable : Where → Bool | .constructor => true | .prototype => false

def Where.old (p : Where) := Descriptor.data (.object p.field) true false p.deletable
def interceptor : Descriptor := .accessor (some 5) (some 7) false true
def fields : Objects.Properties.Fields :=
  {getter := some (some 5),setter := some (some 7),configurable := some true}

def install (p : Where) :=
  let o := match p with | .constructor => root | .prototype => functionParent
  withBoth.setNode p.intrinsic (o.put p.whereKey interceptor)

def ready (p : Where) := (ordinary (install p) "fun" 0).2
def expect (w e c : Bool) : Object :=
  { prototype := some 0,
    properties := [(key "writable",.fresh (flag w)),(key "enumerable",.fresh (flag e)),
                   (key "configurable",.fresh (flag c))] }

def afterProbe (p : Where) : Memory :=
  match p with
  | .constructor => (ready p).setNode 8 ((ordinaryPrototype 9).erase p.whereKey)
  | .prototype => ready p

def final (p : Where) : Memory :=
  match p with
  | .constructor => afterProbe p
  | .prototype => (afterProbe p).setNode 1 functionParent

def own (h : Memory) (i : ObjectId) (k : Objects.Key) :=
  (h.node i).bind (fun o => o.own k)

theorem before :
    own withBoth 0 (key "constructor") = some (.data (.object 2) true false true) ∧
    own withBoth 1 (key "prototype") = none := ⟨rfl,rfl⟩

theorem installs (p : Where) :
    DescriptorScripts.applyFields .object withBoth p.intrinsic p.whereKey fields =
      some (.normal (.object p.intrinsic), install p) ∧
    own (install p) p.intrinsic p.whereKey = some interceptor ∧
    own (ready p) p.intrinsic p.whereKey = some interceptor ∧
    own (ready p) p.target p.whereKey = some p.old ∧
    (ready p).extra = withBoth.extra := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- For any implementation of the accessor callbacks, these accesses
do not reach them. The prototype object's built-in tag is Object and
its ordinary chain has no @@toStringTag override (symbol slot 1). -/
theorem shadow (p : Where) (call : Calls State) (x : V) :
    let h := ready p
    Get call h 9 (key "prototype") (.object 9) 1 (.normal (.object 8),h) ∧
    Get call h p.target p.whereKey (.object p.target) 1 (.normal (.object p.field),h) ∧
    Get call h 8 (.symbol 1) (.object 8) 2 (.normal .undef,h) ∧
    Set call h p.target p.whereKey x (.object p.target) 1
      (.normal true,h.setNode p.target ((if p = .prototype then ordinaryFunction "fun" 0 8
        else ordinaryPrototype 9).put p.whereKey (.data x true false p.deletable))) := by
  cases p <;> exact ⟨Objects.get_iff.mpr rfl, Objects.get_iff.mpr rfl, Objects.get_iff.mpr rfl,
    Objects.set_iff.mpr rfl⟩

theorem probe (p : Where) :
    let h := ready p
    DescriptorScripts.writable h p.target p.whereKey = some (true,h) ∧
    DescriptorScripts.enumerable h p.target p.whereKey = some false ∧
    DescriptorScripts.verifyPresent h p.target p.whereKey p.old (expect true false p.deletable) false =
      some (afterProbe p) ∧
    own (afterProbe p) p.target p.whereKey = (if p.deletable then none else some p.old) ∧
    (afterProbe p).extra = withBoth.extra := by
  cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem cleanup :
    Objects.Deletion.Removed (afterProbe .prototype) 1 (key "prototype")
      (.normal true,final .prototype) ∧
    own (final .prototype) 1 (key "prototype") = none ∧
    own (final .constructor) 0 (key "constructor") = some interceptor :=
  ⟨Objects.Deletion.remove_iff.mp rfl,rfl,rfl⟩

theorem data (p : Where) :
    DescriptorScripts.lookup (final p) "data" = some (str "data") ∧
    (final p).extra.invalid = false := by
  cases p <;> exact ⟨rfl,rfl⟩

end Accessor

end JsProof.Test262.FunctionNew
