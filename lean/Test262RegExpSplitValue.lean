import Test262RegExpCallbackBridge
import Test262RegExpClosureBody

/-! Read the current local on every access. A valueOf object created
inside an accessor or exec has a fresh identity and method. That method
is registered on the live heap before the algorithm requests ToNumber. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open Values (Datum)
open StringScripts (World)
open RegExpClosures (localVar write read_back)
open RegExpMatch (resolve Resolved resolved)

inductive Expr where
  | datum (d : Datum)
  | symbol (k : RegExpProtocol.Kind)
  | variableName (name : String)
  | converting (reply : Option Datum)
  deriving Lean.ToExpr

def body (reply : Option Datum) : StringScripts.Body :=
  ⟨none,match reply with
    | none => .raise
    | some d => .give (.atom (.datum d))⟩

def conversion (reply : Option Datum) : RegExpMatch.Fields :=
  [(Conversion.valueOfKey,.method (body reply))]

def evaluate (h : World) : Expr → Option (Objects.Value × World)
  | .datum d => some (.primitive d,h)
  | .symbol k => if resolve h k.name then some (.symbol k.symbol.id,h) else none
  | .variableName name => do return (← localVar h name,h)
  | .converting reply => do
    let (i,t) ← RegExpMatch.fields h (conversion reply)
    return (.object i,t)

inductive Evaluated (h : World) : Expr → Objects.Value → World → Prop where
  | datum : Evaluated h (.datum d) (.primitive d) h
  | symbol (k : RegExpProtocol.Kind) : Resolved h k.name → Evaluated h (.symbol k) (.symbol k.symbol.id) h
  | variableName : localVar h name = some v → Evaluated h (.variableName name) v h
  | converting : RegExpMatch.fields h (conversion reply) = some (i,t) → h.node i = none →
      Evaluated h (.converting reply) (.object i) t

theorem evaluated (hit : evaluate h e = some (v,t)) : Evaluated h e v t := by
  cases e with
  | datum => cases hit;exact .datum
  | symbol k =>
    rw [evaluate] at hit
    split at hit
    next ok => cases hit;exact .symbol k (resolved ok)
    next => cases hit
  | variableName =>
    rw [evaluate] at hit
    obtain ⟨a,read,done⟩ := Assign.bind_some_iff.mp hit
    cases done
    exact .variableName read
  | converting =>
    rw [evaluate] at hit
    obtain ⟨⟨i,u⟩,built,done⟩ := Assign.bind_some_iff.mp hit
    cases done
    obtain ⟨_,_,_,_,fresh,_,_⟩ := RegExpMatch.object_created built
    exact .converting built fresh

abbrev Mutation := Option (String × Expr)

def change (h : World) : Mutation → Option World
  | none => some h
  | some (name,e) => do
    let (v,t) ← evaluate h e
    return write t name v

inductive Changed (h : World) : Mutation → World → Prop where
  | none : Changed h none h
  | write : Evaluated h e v t → localVar (write t name v) name = some v →
      Changed h (some (name,e)) (write t name v)

theorem changed (ok : change h update = some t) : Changed h update t := by
  cases update with
  | none => cases ok;exact .none
  | some pair =>
    obtain ⟨name,e⟩ := pair
    rw [change] at ok
    obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .write (evaluated hit) (read_back _ _ _)

end JsProof.Test262.RegExpSplitDynamic
