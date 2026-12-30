import ObjectIntlCanonicalProxy

/-!
A live Proxy wrapping a sparse own-property bag. Reflect.get forwards
the third entry from arguments as receiver. Reflect.has receives only
the target and the key. Each callback appends its actual key before
forwarding and proxy invariants run after the forwarding operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Values (Text)
open Options (ascii field)
open Assign (indexKey lengthKey)
open Locales (text)
open Canonical.Effect (Memory Log ordinary log)

inductive Method where
  | read | has
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .read => "get"
  | .has => "has"

inductive Tag where
  | us | de | india | gb
  deriving Repr, Lean.ToExpr, DecidableEq

def Tag.name : Tag → String
  | .us => "en-US"
  | .de => "de-DE"
  | .india => "en-IN"
  | .gb => "en-GB"

def Tag.raw (t : Tag) := ascii t.name

def target : Object :=
  let a := ordinary.put lengthKey (.fresh (ArrayCallback.indexValue 8))
  let a := a.put (indexKey 1) (.fresh (text Tag.us.raw))
  let a := a.put (indexKey 3) (.fresh (text Tag.de.raw))
  let a := a.put (indexKey 5) (.fresh (text Tag.india.raw))
  a.put (indexKey 7) (.fresh (text Tag.gb.raw))

def handler (m : Method) := ordinary.put (field m.name) (.fresh (.object 6))
def initial (m : Method) := Canonical.Effect.realm target (handler m)
def memory (m : Method) (xs : Log) : Memory := {initial m with extra:=xs}
def method (h : Memory) (actor : ObjectId) (op : Method) : Outcome Log (Option ObjectId) :=
  match get Canonical.Effect.reject h actor (field op.name) (.object actor) 2 with
  | some (.normal (.primitive .undef),t) => (.normal none,t)
  | some (.normal (.object 6),t) => (.normal (some 6),t)
  | _ => (.typeError,h)

def lookup (h : Memory) (a : ObjectId) : Proxies.Method → Outcome Log (Option ObjectId)
  | .read => method h a .read
  | _ => (.typeError,h)

def keyValue := Proxies.Presence.keyValue

def read (h : Memory) (f actor base : ObjectId) (k : Key) (receiver : Value) :
    Outcome Log Value :=
  let args := [Value.object base,keyValue k,receiver]
  if f = 6 ∧ actor = 4 ∧ base = 3 ∧ receiver = .object 5 then
    let after := log h (.call f (.object actor) args)
    (get Canonical.Effect.reject after base k receiver after.nodes.length).getD (.typeError,after)
  else (.typeError,h)

def probe (h : Memory) (f : ObjectId) (receiver : Value) (args : List Value) :
    Option (Outcome Log Value) := do
  guard (f = 6 ∧ receiver = .object 4)
  let [.object 3,.primitive (.text name)] := args | none
  let after := log h (.call f receiver args)
  let r ← Proxies.Presence.direct after 3 (.string name)
  return r.map ArrayCallback.boolean

def reader : Proxies.Hooks Log :=
  {Proxies.inert with link:=Canonical.Trap.link,lookup:=lookup,read:=read}

def presence : Proxies.Presence.Hooks Log :=
  ⟨Canonical.Trap.link,fun h a => some (method h a .has),probe⟩

def get (h : Memory) (k : Key) := Proxies.get reader Canonical.Effect.reject h 5 k (.object 5)
def has (h : Memory) (k : Key) := Proxies.Presence.run presence h 5 k

def api : Canonical.Ops Log :=
  let indexed : ArraySearch.Ops Log :=
    {Canonical.Effect.indexed Canonical.Effect.reject with
      get:=fun h i k => Proxies.get reader Canonical.Effect.reject h i k (.object i)
      has:=fun h i k => Proxies.Presence.run presence h i k}
  {Canonical.Effect.ops Canonical.Effect.reject Canonical.Effect.inert with indexed:=indexed}

def args (k : Key) : Method → List Value
  | .read => [.object 3,keyValue k,.object 5]
  | .has => [.object 3,keyValue k]

def append (m : Method) (xs : Log) (op : Method) (k : Key) :=
  if m = op then xs ++ [.call 6 (.object 4) (args k op)] else xs

def keys : Log → List Value
  | [] => []
  | .call _ _ (_::k::_)::xs => k :: keys xs
  | _::xs => keys xs

theorem handlers (m op : Method) (xs : Log) :
    method (memory m xs) 4 op = (.normal (if m = op then some 6 else none),memory m xs) := by
  cases m <;> cases op <;> rfl

end JsProof.Objects.Intl.LocaleTraps
