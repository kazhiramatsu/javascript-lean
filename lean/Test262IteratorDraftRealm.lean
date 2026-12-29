import Test262GeneratorMetaObserve
import Test262ConstructorCalls
import ObjectArrayCreate

/-!
Iterator Join Stage 3 and Joint Iteration Stage 4. These properties are not present in the
ECMA-262 2025 initial realm. Object ids in this projection include
Array.prototype.values and the two iterator prototypes needed by the
constructor rejection example.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorDraft
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii fn hidden Probe)

inductive Method where
  | join | zip | zipKeyed
  deriving DecidableEq, Lean.ToExpr, Repr

def Method.key : Method → String
  | .join => "join"
  | .zip => "zip"
  | .zipKeyed => "zipKeyed"

def base := 2
def ctor := 3
def arrayProto := 4
def valuesId := 5
def arrayIterProto := 6

def Method.id : Method → Nat
  | .join => 7
  | .zip => 8
  | .zipKeyed => 9

def Method.owner : Method → Nat
  | .join => base
  | _ => ctor

def Method.entry (m : Method) : JsProof.Test262.Properties.Method :=
  ⟨if m = .join then ["Iterator","prototype"] else ["Iterator"],m.key,m.key,1⟩

def Method.node (m : Method) := fn 1 m.key 1
def Method.slot (m : Method) := hidden m.key (.object m.id) true

def realm : Store := ⟨[
  {}, {prototype:=some 0},
  {prototype:=some 0,properties:=[Method.join.slot]},
  fn 1 "Iterator" 0 [GeneratorMeta.link base false,Method.zip.slot,Method.zipKeyed.slot],
  {prototype:=some 0,properties:=[hidden "values" (.object valuesId) true]},
  fn 1 "values" 0, {prototype:=some base},
  Method.join.node, Method.zip.node, Method.zipKeyed.node],()⟩

def graph : GeneratorMeta.World :=
  {heap := realm,helpers := .property,slots := [
    (base,.plain),(ctor,.ctor),(Method.join.id,.builtIn),
    (Method.zip.id,.builtIn),(Method.zipKeyed.id,.builtIn)]}

def Installed (m : Method) : Prop :=
  realm.node m.id = some m.node ∧
  graph.data m.owner (key m.key) = some (.object m.id) ∧
  (∀ calls, Get calls realm m.owner (key m.key) (.object m.owner) 1
    (.normal (.object m.id),realm)) ∧
  ¬ Constructors.Constructible (.method m.entry)

theorem installed (m : Method) : Installed m := by
  refine ⟨?_,?_,?_,Constructors.method_not_constructor _⟩
  · cases m <;> rfl
  · cases m <;> rfl
  · intro calls; cases m <;> exact get_iff.mpr rfl

def array := Arrays.build (some arrayProto) 0 []
def created := realm.allocate array
def cursor := created.2.allocate {prototype:=some arrayIterProto}

def evaluateNew (f : Constructors.Callable) : Objects.Completion Unit :=
  if Constructors.isConstructor f then .normal () else .typeError

theorem denied_iff (f : Constructors.Callable) :
    evaluateNew f = .typeError ↔ ¬ Constructors.Constructible f := by
  cases f with
  | ordinary =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (h .ordinary)
  | method m => exact ⟨fun _ => Constructors.method_not_constructor _,fun _ => rfl⟩

structure Attempt : Prop where
  method : Installed .join
  probe : Constructors.HelperReturns (.method Method.join.entry) false
  assertFalse : Constructors.Probe.negated.asserted false
  arrayCreated : Arrays.literal (some arrayProto) [] = some array
  values : ∀ calls, Get calls created.2 created.1 (key "values") (.object created.1) 2
    (.normal (.object valuesId),created.2)
  fresh : created.2.node cursor.1 = none
  inherits : ∀ calls, Get calls cursor.2 cursor.1 (key "join") (.object cursor.1) 3
    (.normal (.object Method.join.id),cursor.2)
  denied : evaluateNew (.method Method.join.entry) = .typeError

theorem rejected : Attempt :=
  ⟨installed _,Constructors.helper_false _,Constructors.Probe.asserts_false _,rfl,
   fun _ => get_iff.mpr rfl,created.2.allocate_fresh _,fun _ => get_iff.mpr rfl,
   (denied_iff _).mpr (installed .join).2.2.2⟩

end JsProof.Test262.IteratorDraft
