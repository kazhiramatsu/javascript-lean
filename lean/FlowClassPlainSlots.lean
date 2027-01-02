import FlowClassPlainExact

/-! Retain the previous slot-only premises to exhibit the regression.
    Only the two closure predicates differ from the checked relation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

inductive SlotStarted : Replacement → World → Prop where
  | datum : SlotStarted (.datum d) initial
  | inline : SlotStarted (.inline b) initial
  | named {h : World} : Slots initial name i h → global.own (key name) = none →
      global.extensible = true →
      (∀ strict, (declare name (.object i)).read (.script strict) (key name) = some (.object i)) →
      SlotStarted (.named name b) (h.setNode globalId (declare name (.object i)).target)
  | hoisted : (∀ strict, (TopLevel.Env.mk global []).declare (.script strict) (key name) .variable =
      some (declare name .undef)) →
      (∀ strict, (declare name .undef).read (.script strict) (key name) = some .undef) →
      SlotStarted (.hoisted name) (initial.setNode globalId (declare name .undef).target)

inductive SlotReceived (h : World) : Subject → Frame → World → Prop where
  | literal : SlotReceived h (.literal s) (receiver (.primitive (.text s))) h
  | returned : ReturnedSlot h (.text s) v t → SlotReceived h (.returned s) (receiver v) t
  | convert : Stringified h (.primitive d) b f t → SlotReceived h (.convert d b) f t
  | ordinary {m : StringPatternPair.Method} : StringScripts.evaluate m.object h = some (x,t) →
      Stringified t x b f u → SlotReceived h (.ordinary m b) f u
  | borrowed : RegExpMatch.Resolved h (StringPatternBorrow.Box.reads .boolean) →
      StringScripts.simple (.boxed (.datum (.flag false))) h = some (.object i,t) →
      StringPatternBorrow.Installed t i .replace u →
      SlotReceived h .borrowed ⟨.object i,i,none⟩ u

inductive SlotQueried (h : World) : Query → Objects.Value → World → Prop where
  | value : SlotQueried h (.value d) (.primitive d) h
  | returned : ReturnedSlot h d v t → SlotQueried h (.returned d) v t

inductive SlotSupplied (h : World) : Replacement → Offered → World → Prop where
  | datum : SlotSupplied h (.datum d) (.primitive d) h
  | inline : Slots h "" i t → SlotSupplied h (.inline b) (.closure i b) t
  | named : (binding name (.object initial.nodes.length)).Read h →
      h.node initial.nodes.length = some (node name initial.nodes.length) →
      SlotSupplied h (.named name b) (.closure initial.nodes.length b) h
  | hoisted : (binding name .undef).Read h → SlotSupplied h (.hoisted name) (.primitive .undef) h

def SlotPrepared (p : Program) (x : Invocation) (b : World) :=
  ∃ h f t u a, SlotStarted p.replacement h ∧ SlotReceived h p.receiver f t ∧
    StringPatternBorrow.Selected f .replace t u ∧ SlotQueried u p.search x.pattern a ∧
    SlotSupplied a p.replacement x.item b ∧ x.self = f.receiver

def SlotVerified (p : Program) :=
  ∃ x h, SlotPrepared p x h ∧ Validated x h p.expected

theorem forget_setup {r h} (ok : Started r h) : SlotStarted r h := by
  cases ok with
  | datum => exact .datum
  | inline => exact .inline
  | named fresh a b c => exact .named fresh.2 a b c
  | hoisted a b => exact .hoisted a b

theorem forget_receiver {h a f t} (ok : Received h a f t) : SlotReceived h a f t := by
  cases ok with
  | literal => exact .literal
  | returned seen => exact .returned seen.2
  | convert seen => exact .convert seen
  | ordinary obj seen => exact .ordinary obj seen
  | borrowed a b c => exact .borrowed a b c

theorem forget_search {h q v t} (ok : Queried h q v t) : SlotQueried h q v t := by
  cases ok with
  | value => exact .value
  | returned seen => exact .returned seen.2

theorem forget_value {h r v t} (ok : Supplied h r v t) : SlotSupplied h r v t := by
  cases ok with
  | datum => exact .datum
  | inline seen => exact .inline seen.2
  | named a b => exact .named a b
  | hoisted a => exact .hoisted a

theorem forget {p} (ok : Verified p) : SlotVerified p := by
  obtain ⟨x,b,⟨h,f,t,u,a,start,recv,sel,queryOk,item,self⟩,done⟩ := ok
  exact ⟨x,b,⟨h,f,t,u,a,forget_setup start,forget_receiver recv,sel,forget_search queryOk,
    forget_value item,self⟩,done⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
