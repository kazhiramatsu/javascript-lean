import Test262IntlLegacyUnwrap
import ObjectDelete

/-!
Fresh fallback symbols belong to the realm, not to a service or to
the well-known symbol table. The receiver may already be initialized
or merely inherit the prototype. The inner instance is newly allocated
on either path, even if optional chaining is disabled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family stored chain)
open IntlLegacy (ready Ready setup withReceiver withBoth receiverId receiverValue createdId
  ownOps localSymbol poison hook hasKey instanceId)
open IntlConstruction (ctor proto)
open ConstructorRealm (instanceObject)
open GeneratorMeta (Store)

inductive Realm where
  | current
  | foreign
  deriving DecidableEq, Repr

def Realm.id : Realm → SymbolId
  | .current => localSymbol
  | .foreign => 14

def Realm.key (r : Realm) := Key.symbol r.id
def description := (bytes "IntlLegacyConstructedSymbol").map Char.toNat
def Realm.describe (r : Realm) (s : SymbolId) := if s = r.id then some description else none
def Realm.ops (r : Realm) := ownOps r.id
def inside : Objects.Value := .object createdId
def linked (r : Realm) := (instanceObject proto).put r.key (stored createdId)
def result (r : Realm) (f : Family) := (withBoth f).setNode receiverId (linked r)

theorem private_key (r : Realm) (wellKnown : Symbols.Constant) : r.id ≠ wellKnown.id := by
  cases r <;> cases wellKnown <;> decide

theorem distinct : Realm.current.id ≠ Realm.foreign.id := by decide

def slots (f : Family) (branded : Bool) :=
  let first := if branded then Intl.register (fun _ _ => false) receiverId f.service else fun _ _ => false
  Intl.register first createdId f.service

def invoke (f : Family) (r : Realm) (enabled : Bool) :=
  Intl.invoke f.service ctor none receiverValue [] (withReceiver f) fun target self _ h =>
    Outcome.after (Intl.construct (IntlConstruction.ops h) (fun _ => proto)
      f.service .omitted target h) fun i t => chain r.ops enabled none self i t

structure Chained (f : Family) (r : Realm) : Prop where
  setup : Ready f
  literal : Creation.Creates hook (IntlLegacy.setup f) (some proto) none
    (.normal receiverValue,withReceiver f)
  belongs : HasInstance.ResultOf r.ops.ordinary (withBoth f) (.object ctor) receiverValue
    (.normal true,withBoth f)
  written : Properties.Applies .object (withBoth f) receiverId r.key (.full (stored createdId))
    (.normal receiverValue,result r f)
  same : invoke f r true = some (.normal receiverValue,result r f)
  disabled : invoke f r false = some (.normal inside,withBoth f)
  distinctIds : inside ≠ receiverValue
  parent : (result r f).node receiverId = some (linked r)
  descriptor : (linked r).own r.key = some (.data inside false false false)
  get : Get poison (result r f) receiverId r.key receiverValue 1 (.normal inside,result r f)
  brand : ∀ b, Intl.initialized (slots f b) f.name inside = true

theorem chained (f : Family) (r : Realm) : Chained f r := by
  have belongs : HasInstance.ResultOf r.ops.ordinary (withBoth f) (.object r.ops.ctor)
      (.object receiverId) (.normal true,withBoth f) := HasInstance.run_iff.mp (by cases r <;> cases f <;> kernel_rfl)
  have wrote : Properties.applyOne .object (withBoth f) receiverId r.key (.full (stored createdId)) =
      some (.normal receiverValue,result r f) := rfl
  have eq := (Intl.Legacy.linked (created:=createdId) (o:=r.ops) belongs).trans wrote
  refine ⟨ready f,.empty,belongs,Properties.applyOne_iff.mp wrote,?_,?_,by decide,rfl,
    Object.own_put ..,?_,?_⟩
  · cases f <;> exact eq
  · cases r <;> cases f <;> kernel_rfl
  · exact ⟨_,.own (o:=linked r) rfl (Object.own_put ..),.data⟩
  · intro b; exact Intl.initialized_here _ _ f.service

end JsProof.Test262.IntlFallback
