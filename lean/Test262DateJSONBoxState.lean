import Test262DateJSONBoxRealm
import ObjectGlobalBinding

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONBox
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V key)
open Values (Number Datum)

inductive Site where
  | global
  | number
  | symbol
  deriving Lean.ToExpr

def Site.id : Site → ObjectId
  | .global => 27
  | .number => 22
  | .symbol => 23

def Site.present (h : H) : Site → Bool
  | .global => true
  | .number => DateUnbound.has (visible h) 26 (key "prototype") (.object 22)
  | .symbol => DateUnbound.has (visible h) 10 (key "prototype") (.object 23)

def Site.Resolves (h : H) : Site → Prop
  | .global => ∀ strict, TopLevel.Goal.thisValue 27 (.script strict) = .object 27
  | .number => IntrinsicOwn.Reads h 26 (key "prototype") (.object 22)
  | .symbol => IntrinsicOwn.Reads h 10 (key "prototype") (.object 23)

theorem Site.resolved {site : Site} {h} (ok : site.present h = true) : site.Resolves h := by
  cases site with
  | global => exact fun _ => rfl
  | number | symbol => exact DateJSONCall.own ok

def add (h : H) (action : Action) : H :=
  register (h.allocate DateHintRealm.fn).2 h.nodes.length action

def install (h : H) (i : ObjectId) (a : Action) : Option H := do
  let (.normal true,t) ← set getter (add h a) i ToJSON.isoKey (.object h.nodes.length)
    (.object i) 3 | none
  return t

def Installed (h : H) (i : ObjectId) (a : Action) (t : H) :=
  h.node h.nodes.length = none ∧ (add h a).node h.nodes.length = some DateHintRealm.fn ∧
  find h.nodes.length (add h a).extra.closures = some a ∧
  Objects.Set getter (add h a) i ToJSON.isoKey (.object h.nodes.length) (.object i) 3 (.normal true,t)

theorem installed {h i a t} (ok : install h i a = some t) : Installed h i a t := by
  unfold install at ok
  obtain ⟨⟨tag,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
  cases tag with
  | normal b =>
    cases b with
    | false => cases rest
    | true =>
      cases rest
      exact ⟨h.allocate_fresh DateHintRealm.fn,h.node_allocate _,found _ _ _,set_iff.mpr ran⟩
  | _ => cases rest

inductive Nonfinite where
  | nan
  | infinity (negative : Bool)
  deriving Lean.ToExpr

def Nonfinite.number : Nonfinite → Number
  | .nan => .nan
  | .infinity b => if b then .negInfinity else .posInfinity

theorem Nonfinite.early (a : Nonfinite) :
    ToJSON.nonfinite (.primitive (.number a.number)) = true := by
  cases a with
  | nan => rfl
  | infinity b => cases b <;> rfl

inductive Input where
  | nil (isNull : Bool)
  | finite (n : Nat)
  | token
  | accessor (x : Nonfinite)
  | numberObject (x : Nonfinite)
  deriving Lean.ToExpr

def trap (i : ObjectId) : Object :=
  {prototype := some 7, properties :=
    [(ToJSON.isoKey,.accessor (some (i+1)) none true true),
     (Conversion.valueOfKey,.fresh (.object (i+2)))]}

def literal (h : H) (x : Nonfinite) : H :=
  let u := (h.allocate (trap h.nodes.length)).2
  add (add u (.raise [])) (.yields (.primitive (.number x.number)))

def boxed (h : H) (x : Nonfinite) :=
  remember (h.allocate (wrapper 22)).2 h.nodes.length (.primitive (.number x.number))

theorem constructed (h : H) (x : Nonfinite) :
    Assign.freshBox realm.wrapperPrototype realm.remember h (.primitive (.number x.number)) =
      some (.normal h.nodes.length,boxed h x) ∧
    (boxed h x).node h.nodes.length = some (wrapper 22) ∧
    find h.nodes.length (boxed h x).extra.wrappers = some (.primitive (.number x.number)) :=
  ⟨rfl,h.node_allocate _,found _ _ _⟩

def evaluate (h : H) : Input → Option (V × H)
  | .nil b => some (.primitive (if b then .null else .undef),h)
  | .finite n => some (.primitive (.number (.ofNat n)),h)
  | .token => some (.symbol symbol,h)
  | .accessor x => some (.object h.nodes.length,literal h x)
  | .numberObject x => do
    guard (Site.number.present h)
    let t ← install (boxed h x) h.nodes.length (.raise [])
    return (.object h.nodes.length,t)

inductive Evaluated (h : H) : Input → V → H → Prop where
  | nil : Evaluated h (.nil b) (.primitive (if b then .null else .undef)) h
  | finite : Evaluated h (.finite n) (.primitive (.number (.ofNat n))) h
  | token : Evaluated h .token (.symbol symbol) h
  | accessor : h.node h.nodes.length = none → Evaluated h (.accessor x)
      (.object h.nodes.length) (literal h x)
  | numberObject {x : Nonfinite} : Site.number.Resolves h →
      Assign.freshBox realm.wrapperPrototype realm.remember h (.primitive (.number x.number)) =
        some (.normal h.nodes.length,u) →
      Installed u h.nodes.length (.raise []) t →
      Evaluated h (.numberObject x) (.object h.nodes.length) t

theorem evaluated {h r v t} (ok : evaluate h r = some (v,t)) : Evaluated h r v t := by
  cases r with
  | nil => cases ok; exact .nil
  | finite => cases ok; exact .finite
  | token => cases ok; exact .token
  | accessor => cases ok; exact .accessor (h.allocate_fresh (trap h.nodes.length))
  | numberObject x =>
    rw [evaluate] at ok
    obtain ⟨present,rest⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨_,placed,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .numberObject (Site.resolved present) (constructed h x).1 (installed placed)

end JsProof.Test262.DateJSONBox
