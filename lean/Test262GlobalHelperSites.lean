import Test262GlobalLayerNested
import Test262FunctionNewRealm
import Test262EvalPreflightGate
import Test262LexicalDynamicState

/-!
Ordinary global object at index 2, fresh function/prototype pairs and nonconfigurable Script bindings. Installing a new global function redefines a configurable property or updates the value of an eligible permanent property. A bare var preserves either existing descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalHelper
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V Reader piece literal same prevent)
open JsProof.Objects.Properties (Applied Fields define_iff)
open DescriptorScripts (Store normalObject verifyPresent)

inductive Category where
  | variable | function
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Position where
  | fresh | configurable | permanent
  deriving Repr, DecidableEq, Lean.ToExpr

def Position.name : Position → String
  | .fresh => "brandNew"
  | .configurable => "configurable"
  | .permanent => "nonConfigurable"

def Position.slot (p : Position) := key p.name
def Position.id : Position → ObjectId
  | .fresh => 4
  | .configurable => 6
  | .permanent => 8

def typeCheck (k : Category) (p : Position) (g : Object) :=
  match k with
  | .variable => EvalPreflight.canVar g p.name
  | .function => EvalPreflight.canFunction g p.name

def fields (g : Object) (p : Position) (id : ObjectId) : Fields :=
  match g.own p.slot with
  | some d =>
    if d.configurable then .full (varProperty (.object id)) else { value := some (.object id) }
  | none => .full (varProperty (.object id))

def publish (k : Category) (p : Position) (h : Store) : Option Store := do
  let g ← h.node 2
  guard (typeCheck k p g)
  match k with
  | .variable => return h.setNode 2 (← LexicalDynamic.declare g p.slot false)
  | .function =>
    let (i,t) := FunctionNew.ordinary h p.name 0
    let o ← Objects.Properties.define g p.slot (fields g p i)
    let (.normal true,u) ← set DescriptorScripts.invoke (t.setNode 2 o) 2 p.slot
      (.object i) (.object 2) 1 | none
    return u

def value : Category → Position → V
  | .variable,.fresh => .undef
  | .variable,_ => number 0
  | .function,p => .object p.id

def slot : Category → Position → Descriptor
  | .variable,.fresh => varProperty .undef
  | .variable,.configurable => .data (number 0) false false true
  | .variable,.permanent => .data (number 0) false false false
  | .function,p => varProperty (.object p.id)

def prior (k : Category) (cfg : Bool) :=
  let w := decide (k = .function) && !cfg
  Descriptor.data (number 0) w w cfg

def propertyFields (k : Category) (cfg : Bool) : Fields :=
  match k,cfg with
  | .function,true => {value := some (number 0),configurable := some true}
  | _,_ => .full (prior k cfg)

def insert (k : Category) (p : Position) (h : Store) (g : Object) : Store :=
  let u := match k with
    | .variable => h
    | .function => (FunctionNew.ordinary h p.name 0).2
  u.setNode 2 (g.put p.slot (slot k p))

def empty : Object := {}
def start : Store := ⟨[{},GeneratorMeta.fn 0 "" 0,empty],{}⟩
def fresh (k : Category) := empty.put Position.fresh.slot (slot k .fresh)
def first (k : Category) := insert k .fresh start empty
def partialSetup (k : Category) := (fresh k).put Position.configurable.slot (prior k true)
def both (k : Category) := (partialSetup k).put Position.permanent.slot (prior k false)
def sealed (k : Category) := {both k with extensible := false}
def staged (k : Category) := (first k).setNode 2 (sealed k)
def second (k : Category) := insert k .configurable (staged k) (sealed k)
def intermediate (k : Category) :=
  (sealed k).put Position.configurable.slot (slot k .configurable)
def survivor (k : Category) :=
  if k = .variable then (intermediate k).erase Position.configurable.slot else intermediate k
def remaining (k : Category) := (second k).setNode 2 (survivor k)
def third (k : Category) := insert k .permanent (remaining k) (survivor k)
def final (k : Category) := (survivor k).put Position.permanent.slot (slot k .permanent)

def before (k : Category) : Position → Store
  | .fresh => start
  | .configurable => staged k
  | .permanent => remaining k

def bound (k : Category) : Position → Store
  | .fresh => first k
  | .configurable => second k
  | .permanent => third k

def result (k : Category) : Position → Store
  | .fresh => first k
  | .configurable => remaining k
  | .permanent => third k

def old (k : Category) : Position → Object
  | .fresh => empty
  | .configurable => sealed k
  | .permanent => survivor k

def current (k : Category) : Position → Object
  | .fresh => fresh k
  | .configurable => intermediate k
  | .permanent => final k

def Issued (k : Category) (p : Position) :=
  let h := before k p
  let g := old k p
  let t := bound k p
  let o := current k p
  h.node 2 = some g ∧ typeCheck k p g = true ∧
  publish k p h = some t ∧ t.node 2 = some o ∧
  o.own p.slot = some (slot k p) ∧
  Get DescriptorScripts.invoke t 2 p.slot (.object 2) 1 (.normal (value k p),t) ∧
  match k with
  | .variable => LexicalDynamic.declare g p.slot false = some o
  | .function =>
    let (i,u) := FunctionNew.ordinary h p.name 0
    i = p.id ∧ h.node i = none ∧
    u.node i = some (FunctionNew.ordinaryFunction p.name 0 h.nodes.length) ∧
    Applied g p.slot (fields g p i) o ∧
    Objects.Set DescriptorScripts.invoke (u.setNode 2 o) 2 p.slot (.object i) (.object 2) 1
      (.normal true,t)

theorem issued (k : Category) (p : Position) : Issued k p := by
  cases k with
  | «variable» => cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl,rfl⟩
  | function =>
    cases p <;> exact ⟨rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl,
      rfl,rfl,rfl,define_iff.mp rfl,set_iff.mpr rfl⟩

def Prepared (k : Category) :=
  Applied (fresh k) Position.configurable.slot (propertyFields k true) (partialSetup k) ∧
  Applied (partialSetup k) Position.permanent.slot (propertyFields k false) (both k) ∧
  (sealed k).extensible = false ∧ (staged k).node 2 = some (sealed k) ∧
  (sealed k).properties = (both k).properties

theorem prepared (k : Category) : Prepared k := by
  cases k <;> exact ⟨define_iff.mp rfl,define_iff.mp rfl,rfl,rfl,rfl⟩

end JsProof.Test262.GlobalHelper
