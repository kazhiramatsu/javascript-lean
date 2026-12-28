import Test262TemporalNowSyntax

/-!
Each Script variable is instantiated before the first clock read. Both
declarations remain readable through the same environment, including
the optional string captured before asking for the zoned dates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

open TopLevel (Env)

def first := key "instant1"
def last := key "instant2"
def before := key "systemTimeZone"
def explicit := key "resultExplicit"
def implicit := key "resultImplicit"

def Vars (s : Bool) (i j : ObjectId) :=
  let goal := TopLevel.Goal.script s
  ∃ a b c d : Env,
    (Env.mk {} []).declare goal first .variable = some a ∧
    a.declare goal last .variable = some b ∧
    b.read goal first = some .undef ∧ b.read goal last = some .undef ∧
    b.assign goal first (.object i) = some c ∧
    c.read goal first = some (.object i) ∧ c.read goal last = some .undef ∧
    c.assign goal last (.object j) = some d ∧
    d.read goal first = some (.object i) ∧ d.read goal last = some (.object j)

theorem variables (s : Bool) (i j : ObjectId) : Vars s i j := by
  let start : Object := {}
  let a := start.put first (TopLevel.varProperty .undef)
  let b := a.put last (TopLevel.varProperty .undef)
  let c := b.put first (TopLevel.varProperty (.object i))
  let d := c.put last (TopLevel.varProperty (.object j))
  exact ⟨⟨a,[]⟩,⟨b,[]⟩,⟨c,[]⟩,⟨d,[]⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def store (e : Env) (k : Key) (v : V) := e.push k ⟨some v,false⟩
def reserve (e : Env) (k : Key) := e.push k TopLevel.Kind.constant.initial

def Pair (s saved : Bool) (i j : ObjectId) :=
  let goal := TopLevel.Goal.script s
  ∀ g, ∃ a b c d e f : Env,
    (if saved then (Env.mk g []).declare goal before .constant else some (Env.mk g [])) = some a ∧
    a.declare goal explicit .constant = some b ∧
    b.declare goal implicit .constant = some c ∧
    (if saved then c.initialize before Field.zone.result else some c) = some d ∧
    d.read goal explicit = none ∧ d.read goal implicit = none ∧
    d.initialize explicit (.object i) = some e ∧
    e.read goal explicit = some (.object i) ∧ e.read goal implicit = none ∧
    e.initialize implicit (.object j) = some f ∧
    f.read goal implicit = some (.object j) ∧ f.read goal explicit = some (.object i) ∧
    f.target = g ∧ (saved = true →
      e.read goal before = some Field.zone.result ∧ f.read goal before = some Field.zone.result)

theorem pair (s saved : Bool) (i j : ObjectId) : Pair s saved i j := by
  intro g
  let a := if saved then reserve ⟨g,[]⟩ before else Env.mk g []
  let b := reserve a explicit
  let c := reserve b implicit
  let d := if saved then store c before Field.zone.result else c
  let e := store d explicit (.object i)
  let f := store e implicit (.object j)
  refine ⟨a,b,c,d,e,f,?_⟩
  cases saved
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by intro h; cases h⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩


end JsProof.Test262.TemporalNow
