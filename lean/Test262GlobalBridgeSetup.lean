import Test262GlobalBridgeBatch
import Test262GlobalLayerFlow
import Test262LexicalDynamicState
import ObjectGlobalFunction

/-!
Model successful outer instantiation, lexical initialization, and any permitted intervening Script before exercising the rejection path. All Script var and function bindings created here are nonconfigurable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalBridge
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (room reserve pending installed)
open EvalPreflight (Kind Name Definable canVar canFunction)
open GlobalLayer (initial)
open JsProof.Objects.Properties (Applied define_iff)

def blank : Env := ⟨{},[]⟩
def kLet := key "test262Let"
def kConst := key "test262Const"
def kClass := key "test262Class"
def kVar := key "test262Var"
def kFn := key "test262Fn"
def slot (k : Key) (v : Objects.Value) := blank.target.put k (varProperty v)
def hasVar := slot kVar .undef

def pendingNames := pending (pending (pending blank kLet true) kConst false) kClass true
def bodyStart (variableFirst : Bool) :=
  {pendingNames with target := if variableFirst then hasVar else blank.target}
def first (v : Bool) := installed (bodyStart v) kLet true .undef
def second (v : Bool) := installed (first v) kConst false (.primitive .null)
def third (v : Bool) := installed (second v) kClass true (.object 4)
def classObject := GeneratorMeta.fn 1 "test262Class" 0 [GeneratorMeta.link 3 false]
def classHeap (v : Bool) :=
  (((initial (second v).target).allocate (FunctionNew.ordinaryPrototype 4)).2.allocate classObject).2
def replaced := slot kVar (.object 6)
def prior := {third true with target := replaced}
def fnOnly := slot kFn (.object 4)
def both : Env := ⟨fnOnly.put kVar (varProperty .undef),[]⟩

def createNames (strict : Bool) : Option Env := do
  let e ← reserve strict blank kLet true
  let t ← reserve strict e kConst false
  reserve strict t kClass true

def Prepared (strict v : Bool) :=
  let code : Declarations := ⟨[kLet,kConst,kClass],if v then [⟨.binding,"test262Var"⟩] else []⟩
  Decision blank code none ∧
  createNames strict = some pendingNames ∧
  (if v then LexicalDynamic.declare pendingNames.target kVar false = some (bodyStart v).target
   else bodyStart v = pendingNames) ∧
  (bodyStart v).initialize kLet .undef = some (first v) ∧
  (first v).initialize kConst (.primitive .null) = some (second v) ∧
  (classHeap v).node 3 = some (FunctionNew.ordinaryPrototype 4) ∧
  (classHeap v).node 4 = some classObject ∧
  (pending (second v) kClass false).initialize kClass (.object 4) =
    some (installed (pending (second v) kClass false) kClass false (.object 4)) ∧
  (second v).initialize kClass (.object 4) = some (third v) ∧
  (third v).read (.script strict) kClass = some (.object 4)

theorem prepare (strict v : Bool) : Prepared strict v := by
  cases v <;> exact ⟨preflight_iff.mp rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def one (kind : EvalPreflight.Kind) (name : String) : Declarations := ⟨[],[⟨kind,name⟩]⟩

def Replacement :=
  let (i,h) := FunctionNew.ordinary (classHeap true) "test262Var" 0
  let joined := h.setNode 2 replaced
  Decision (third true) (one .binding "test262Var") none ∧
  LexicalDynamic.declare (third true).target kVar false = some (third true).target ∧
  Decision (third true) (one .ordinary "test262Var") none ∧
  i = 6 ∧ h.node 2 = some (third true).target ∧
  h.node 6 = some (FunctionNew.ordinaryFunction "test262Var" 0 5) ∧
  Applied (third true).target kVar {value := some (.object i)} replaced ∧
  Objects.Set GlobalTop.absent joined 2 kVar (.object i) (.object 2) 1 (.normal true,joined) ∧
  prior.target.own kVar = some (varProperty (.object i)) ∧ prior.locals = (third true).locals

theorem replaced_var : Replacement :=
  ⟨preflight_iff.mp rfl,rfl,preflight_iff.mp rfl,rfl,rfl,rfl,define_iff.mp rfl,
    set_iff.mpr rfl,rfl,rfl⟩

def FunctionsFirst (strict : Bool) :=
  let (i,h) := FunctionNew.ordinary (initial blank.target) "test262Fn" 0
  let fn := h.setNode 2 fnOnly
  Decision blank ⟨[],[⟨.binding,"test262Var"⟩,⟨.ordinary,"test262Fn"⟩]⟩ none ∧
  i = 4 ∧ h.node i = some (FunctionNew.ordinaryFunction "test262Fn" 0 3) ∧
  GlobalVar.FunctionBound 2 GlobalTop.absent h kFn i fn ∧
  GlobalVar.Introduced 2 strict fn kVar (h.setNode 2 both.target) ∧
  both.target.own kFn = some (varProperty (.object i)) ∧
  both.target.own kVar = some (varProperty .undef)

theorem functions_first (strict : Bool) : FunctionsFirst strict :=
  ⟨preflight_iff.mp rfl,rfl,rfl,GlobalVar.functionBound _ rfl,GlobalVar.introduced rfl _,
    rfl,rfl⟩

def beforeLock := slot counter falseV
def locked : Env := ⟨{beforeLock with extensible := false},[]⟩

theorem lock (strict : Bool) :
    GlobalTop.Initialized strict counter falseV ∧
    locked.target = {beforeLock with extensible := false} ∧ oldValue strict locked :=
  ⟨GlobalTop.initialized ..,rfl,rfl,fun _ => get_iff.mpr rfl⟩

def yes := key "test262Configurable"
def no := key "test262NonConfigurable"
def emptyProperty (cfg : Bool) := Descriptor.data Objects.Value.undef false false cfg
def firstSlot := blank.target.put yes (emptyProperty true)
def dual : Env := ⟨firstSlot.put no (emptyProperty false),[]⟩
def shadowed := installed (pending dual yes true) yes true .undef

def Shadow :=
  Applied blank.target yes {configurable := some true} firstSlot ∧
  Applied firstSlot no {configurable := some false} dual.target ∧
  Decision dual ⟨[yes],[]⟩ none ∧
  reserve false dual yes true = some (pending dual yes true) ∧
  (pending dual yes true).initialize yes .undef = some shadowed ∧
  shadowed.read (.script false) yes = some .undef ∧
  shadowed.target.own yes = some (emptyProperty true) ∧
  shadowed.target.own no = some (emptyProperty false)

theorem shadows : Shadow :=
  ⟨define_iff.mp rfl,define_iff.mp rfl,preflight_iff.mp rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.GlobalBridge
