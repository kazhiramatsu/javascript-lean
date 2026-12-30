import Test262StringReplacePlainClosure

/-! First evaluate the search term, then the replacer. Reading a
declared callback must return the original function identity.
Inline function expressions allocate only now. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplacePlain
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open StringPatternBorrow (initial)
open PrimitiveHome (key)
open RegExpIterator (globalId)

inductive Query where
  | value (d : Datum)
  | returned (d : Datum)
  deriving Lean.ToExpr

def query (h : World) : Query → Objects.Value × World
  | .value d => (.primitive d,h)
  | .returned d => immediate h d

inductive Queried (h : World) : Query → Objects.Value → World → Prop where
  | value : Queried h (.value d) (.primitive d) h
  | returned : Immediate h d v t → Queried h (.returned d) v t

theorem queried (h : World) (p : Query) : Queried h p (query h p).1 (query h p).2 := by
  cases p with
  | value => exact .value
  | returned d => exact .returned (returned h d)

inductive Offered where
  | primitive (d : Datum)
  | closure (fn : ObjectId) (b : Body)

def Offered.value : Offered → Objects.Value
  | .primitive d => .primitive d
  | .closure fn _ => .object fn

def Offered.ops : Offered → Strings.Protocol.Ops State
  | .primitive _ => ⟨operations,StringEdition.symbol,StringCallback.primitiveGet⟩
  | .closure fn b => StringCallback.ops fn b.callback

def binding (name : String) (v : Objects.Value) : RegExpMatch.Lookup :=
  ⟨globalId,key name,v⟩

def offer (h : World) : Replacement → Option (Offered × World)
  | .datum d => some (.primitive d,h)
  | .inline b =>
    let (i,t) := allocate h ""
    some (.closure i b,t)
  | .named name b => do
    let fn := initial.nodes.length
    guard ((binding name (.object fn)).check h)
    guard (decide (h.node fn = some (node name fn)))
    return (.closure fn b,h)
  | .hoisted name => do
    guard ((binding name .undef).check h)
    return (.primitive .undef,h)

inductive Supplied (h : World) : Replacement → Offered → World → Prop where
  | datum : Supplied h (.datum d) (.primitive d) h
  | inline : Allocated h "" i t → Supplied h (.inline b) (.closure i b) t
  | named : (binding name (.object initial.nodes.length)).Read h →
      h.node initial.nodes.length = some (node name initial.nodes.length) →
      Supplied h (.named name b) (.closure initial.nodes.length b) h
  | hoisted : (binding name .undef).Read h → Supplied h (.hoisted name) (.primitive .undef) h

theorem supplied (ok : offer h r = some (y,t)) : Supplied h r y t := by
  cases r with
  | datum => cases ok; exact .datum
  | inline => cases ok; exact .inline (allocated h "")
  | named =>
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,fn,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .named (RegExpMatch.Lookup.read (GeneratorMeta.guarded read))
      (of_decide_eq_true (GeneratorMeta.guarded fn))
  | hoisted =>
    obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .hoisted (RegExpMatch.Lookup.read (GeneratorMeta.guarded read))

end JsProof.Test262.StringReplacePlain
