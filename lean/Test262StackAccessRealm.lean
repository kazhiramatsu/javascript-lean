import Test262StackAccessCore
import Test262GeneratorMetaRealm

/-!
Two distinct intrinsic realms. Accessor functions carry name and length descriptors and no constructor prototype. Named calls resolve to this getter or setter. A nested own setter is delegated to the supplied semantics. An unsupported nested dispatch cannot be counted as TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackAccess
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorIdentity (Target seed place isError Branded)
open JsProof.Objects.Iteration

inductive Role where
  | get | set
  deriving Repr, Lean.ToExpr, DecidableEq

def Role.word : Role → String
  | .get => "get"
  | .set => "set"
def Role.label (r : Role) := r.word ++ " stack"
def Role.length : Role → Nat
  | .get => 0
  | .set => 1

inductive Realm where
  | local_ | foreign
  deriving Repr, Lean.ToExpr, DecidableEq

def Realm.whereFrom : Realm → Target
  | .local_ => .here
  | .foreign => .other
def Realm.home (a : Realm) := a.whereFrom.proto (.basic .error)
def Realm.base : Realm → Nat
  | .local_ => seed.nodes.length
  | .foreign => seed.nodes.length+2
def Realm.fn (a : Realm) (r : Role) := a.base + r.length
def Realm.body (a : Realm) (r : Role) :=
  GeneratorMeta.fn a.whereFrom.functionRoot r.label r.length
def Realm.desc (a : Realm) := Descriptor.accessor (some (a.fn .get)) (some (a.fn .set)) false true
def Realm.prototype (a : Realm) :=
  (a.whereFrom.prototypeObject (.basic .error)).put key a.desc
def Realm.add (a : Realm) (h : Store) : Store :=
  let t := h.setNode a.home a.prototype
  (place (place t false (a.body .get)).2 false (a.body .set)).2

def start := Realm.foreign.add (Realm.local_.add seed)
def home := Realm.local_.home
def getter := Realm.local_.fn .get
def setter := Realm.local_.fn .set

structure Linked (a : Realm) (h : Store) : Prop where
  home : h.node a.home = some a.prototype
  own : a.prototype.own key = some a.desc
  getter : h.node (a.fn .get) = some (a.body .get)
  setter : h.node (a.fn .set) = some (a.body .set)
  unmarked : isError h (.object a.home) = false

theorem linked (a : Realm) : Linked a start := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem distinct : home ≠ Realm.foreign.home ∧ getter ≠ Realm.foreign.fn .get ∧
    setter ≠ Realm.foreign.fn .set ∧ getter ≠ setter := by decide

theorem label (a : Realm) (r : Role) :
    let o := a.body r
    start.node (a.fn r) = some o ∧
    o.own (varKey "name") = some (.data (text (ascii r.label)) false false true) ∧
    o.own (varKey "length") = some (.data (.primitive (.number (.ofNat r.length))) false false true) ∧
    o.own ErrorIdentity.prototypeKey = none := by
  cases a <;> cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

def runCall (other : Calls (List ObjectId)) (render : Render) : Calls (List ObjectId) :=
  fun id self args h =>
    if id = getter ∨ id = Realm.foreign.fn .get then getStack render h self
    else if id = setter ∨ id = Realm.foreign.fn .set then
      let parent := if id = setter then home else Realm.foreign.home
      (setStack other h parent self (args.headD .undef)).getD (.throwValue (.symbol 999),h)
    else other id self args h

def unused : Calls (List ObjectId) := fun _ _ _ h => (.throwValue (.symbol 999),h)
def callbacks (render : Render) := runCall unused render

theorem home_get (a : Realm) (render : Render) :
    Get (callbacks render) start a.home key (.object a.home) 1 (.normal .undef,start) := by
  cases a <;> exact get_iff.mpr rfl

theorem home_set (a : Realm) (render : Render) (s : Text) :
    Set (callbacks render) start a.home key (text s) (.object a.home) 1 (.typeError,start) := by
  cases a <;> exact set_iff.mpr rfl

theorem foreign_set (render : Render) (s : Text) :
    setStack (callbacks render) start home (.object Realm.foreign.home) (text s) =
      some (.typeError,start) ∧
    Set (callbacks render) start Realm.foreign.home key (text s) (.object Realm.foreign.home)
      start.nodes.length (.typeError,start) ∧
    setStack unused start Realm.foreign.home (.object Realm.foreign.home) (text s) =
      some (.typeError,start) :=
  ⟨rfl,set_iff.mpr rfl,refuses_home _ _ _ _⟩

end JsProof.Test262.StackAccess
