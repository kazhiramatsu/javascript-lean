import Test262SmFieldBindingEval
import ObjectDefineOwn

/-!
Ordinary class pair and receiver allocation, inferred field arrow names and CreateDataPropertyOrThrow. A fresh definition yields full data attributes and the exact ordinary read, preserving every other object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFieldBinding
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

abbrev k := key "field"

def put (h : Store) (i : Nat) (v : V) : Option Store := do
  let o ← h.node i
  guard (o.own k).isNone
  guard o.extensible
  pure (h.setNode i (o.put k (.fresh v)))

def NewField (h : Store) (i : Nat) (v : V) (t : Store) :=
  ∃ o, h.node i = some o ∧ o.own k = none ∧ o.extensible = true ∧
    t = h.setNode i (o.put k (.fresh v))

theorem put_iff {h i v t} : put h i v = some t ↔ NewField h i v t := by
  constructor
  · intro ok
    obtain ⟨o,found,ok⟩ := unpack ok
    obtain ⟨_,noneYet,ok⟩ := unpack ok
    obtain ⟨_,can,ok⟩ := unpack ok
    have missing := guarded noneYet
    have nil : o.own k = none := by
      cases own : o.own k with
      | none => rfl
      | some _ => rw [own] at missing;cases missing
    cases ok
    exact ⟨o,found,nil,guarded can,rfl⟩
  · rintro ⟨o,found,nil,can,rfl⟩
    refine repack found ?_
    rw [nil,can];rfl

theorem NewField.effects {h i v t} (created : NewField h i v t) :
    ∃ o u, h.node i = some o ∧ t.node i = some u ∧
      Properties.Applied o k (.full (.fresh v)) u ∧ u.own k = some (.fresh v) ∧
      Get deny t i k (.object i) 1 (.normal v,t) ∧
      ∀ j, j ≠ i → t.node j = h.node j := by
  obtain ⟨o,node,nil,can,rfl⟩ := created
  let u := o.put k (.fresh v)
  have set := Heap.node_setNode node u
  have own := o.own_put k (.fresh v)
  exact ⟨o,u,node,set,Properties.define_iff.mp ((Properties.create_iff nil).mpr ⟨rfl,can,rfl⟩),
    own,⟨_,.own set own,.data⟩,fun _ ne => h.node_setNode_other ne u⟩

-- Allocate the receiver of the default base constructor. Its body is
-- empty. The field initializer runs on this receiver before it escapes.
def make (h : Store) (i : Nat) := SmSuperSpread.builder false [] h i [] i

theorem make_iff {h i j t} :
    make h i = some (j,t) ↔ SmSuperSpread.Built false [] h [] i j t :=
  SmSuperSpread.build_iff

theorem made {h i j t} (created : SmSuperSpread.Built false [] h [] i j t) :
    ∃ proto, Get deny h i (key "prototype") (.object i) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (j,t) ∧ h.node j = none := by
  obtain ⟨_,proto,fresh,get,allocated,absent,done⟩ := created.effects
  change t = fresh at done
  exact ⟨proto,get,done ▸ allocated,absent⟩

def Case.binding (p : Case) := p.form.binding p.outer
def Case.name (p : Case) := p.binding.getD p.outer
def Case.initial (p : Case) := SmSuperSpread.install FunctionNew.start p.name 0
abbrev ctor := FunctionNew.start.nodes.length+1

theorem pair (p : Case) :
    p.initial.node ctor = some (TargetSuper.constructor p.name 0 1 4) ∧
    p.initial.node 4 = some (TargetSuper.proto (some 0) ctor) :=
  let proof := TargetSuper.materialized TargetSuper.origin p.name 0 FunctionNew.start
  ⟨proof.2.2.2.1,proof.2.2.1⟩

def Case.frame (p : Case) (ph : Phase) := Frame.mk p.outer p.binding ctor ph

def arrow := GeneratorMeta.fn 1 "field" 0

theorem newlyNamed (h : Store) :
    h.node h.nodes.length = none ∧ (h.allocate arrow).2.node h.nodes.length = some arrow ∧
      arrow.own (key "name") = some (.data (str "field") false false true) ∧
      arrow.own (key "prototype") = none :=
  ⟨h.allocate_fresh arrow,h.node_allocate arrow,rfl,rfl⟩

end JsProof.Test262.SmFieldBinding
