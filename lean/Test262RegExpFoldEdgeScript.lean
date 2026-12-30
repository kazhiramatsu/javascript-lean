import Test262RegExpFoldEdgeInvoke

/-! All direct assertions run on fresh literals. Neither the expression
nor the resulting array is stored or used again. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldEdge
open Objects
open Values (Text)
open Objects.RegExpFold (Enclosure)
open TypedArrayBrands (Tokens Reader)
open RegExpCursor (initial create)

def execute (g : Group) : Option StringScripts.World := do
  let p ← RegExpFold.compile g.input
  let (c,h) := create ⟨p.rule.layout g.shape,p.flags⟩ initial
  let (.normal a,t) ← invoke p.rule g.shape c.id g.subject h | none
  guard (decide (a.isSome = g.expected))
  return t

def Group.check (g : Group) := (execute g).isSome

def Group.Passed (g : Group) :=
  ∃ p, RegExpFold.Decoded g.input p ∧
    let (c,h) := create ⟨p.rule.layout g.shape,p.flags⟩ initial
    initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧
    c.code = p.rule.layout g.shape ∧
    ∃ a t, Invoked p.rule g.shape c.id g.subject h (.normal a,t) ∧ a.isSome = g.expected

theorem passed {g : Group} (ok : g.check = true) : g.Passed := by
  unfold Group.check at ok
  cases ran : execute g with
  | none => rw [ran] at ok; cases ok
  | some u =>
    obtain ⟨p,parsed,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨unused,node,eq⟩ := RegExpCursor.allocated ⟨p.rule.layout g.shape,p.flags⟩ initial
    refine ⟨p,RegExpFold.decoded parsed,unused,node,eq,?_⟩
    obtain ⟨⟨result,t⟩,hit,done⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | throwValue | typeError => cases done
    | normal a =>
      obtain ⟨_,yes,_⟩ := Assign.bind_some_iff.mp done
      exact ⟨a,t,invoked hit,of_decide_eq_true (GeneratorMeta.guarded yes)⟩

def check (p : Program) := p.all Group.check
def Verified (p : Program) := ∀ g ∈ p, g.Passed

theorem verified (ok : check p = true) : Verified p := by
  induction p with
  | nil => intro _ no; cases no
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro x member
    cases member with
    | head => exact passed head
    | tail _ prior => exact ih tail x prior

end JsProof.Test262.RegExpFoldEdge
