import Test262HarnessProbe

/-!
Each reset allocates a fresh ordinary target. The descriptor literal,
method identities and property key survive both calls. The accessor bodies
are concise methods without an own prototype. Getter evaluation uses the
ordinary call model with the receiver and returns its parsed literal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)

inductive Kind where
  | data (writable : Bool)
  | accessor
  deriving Lean.ToExpr

structure Input where
  symbol : Bool
  enumerable : Bool
  configurable : Bool
  kind : Kind
  value : Nat
  deriving Lean.ToExpr

def number (n : Nat) : V := .primitive (.number (.ofNat n))

def keyOf (symbol : Bool) : Key := if symbol then .symbol 1 else key "prop"

def Input.properties (p : Input) : Object :=
  let d := normalObject.put (key "enumerable") (.fresh (flag p.enumerable))
  d.put (key "configurable") (.fresh (flag p.configurable))

def construct (p : Input) : Option (ObjectId × Store) := do
  let h : Store := if p.symbol then ⟨[{}],{symbols := 2}⟩ else DescriptorScripts.fresh
  match p.kind with
  | .data w =>
    let d := p.properties.put (key "writable") (.fresh (flag w))
    return h.allocate (d.put (key "value") (.fresh (number p.value)))
  | .accessor =>
    let (.normal g,t) := DescriptorScripts.functionObject h
      (.constant (.constant (.whole false p.value))) normalObject | none
    let (.normal s,u) := DescriptorScripts.functionObject t .empty normalObject | none
    let d := p.properties.put (key "get") (.fresh g)
    return u.allocate (d.put (key "set") (.fresh s))

def install (h : Store) (d : ObjectId) (k : Key) : Option Frame := do
  let (i,t) := h.allocate normalObject
  let (.normal _,u) ← DescriptorScripts.defineSingle t false (.object i) (asValue k)
    (.object d) | none
  guard (!u.extra.invalid)
  return ⟨u,i,k⟩

theorem fresh_target {h d k f} (ok : install h d k = some f) :
    h.node f.id = none ∧ f.name = k ∧
    ∃ v, DescriptorScripts.defineSingle (h.allocate normalObject).2 false (.object f.id)
      (asValue k) (.object d) = some (.normal v,f.h) := by
  unfold install at ok
  obtain ⟨⟨r,u⟩,hit,last⟩ := unpack ok
  cases r with
  | normal v =>
    obtain ⟨_,_,eq⟩ := unpack last
    cases eq
    exact ⟨h.allocate_fresh normalObject,rfl,_,hit⟩
  | _ => cases last

end JsProof.Test262.HarnessRestore
