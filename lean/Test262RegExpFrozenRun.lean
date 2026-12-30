import Test262RegExpFrozenThrow

/-! Each assertion fetches a new descriptor. The two caught errors
are sequenced on the same receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpFrozen
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)

structure Program where
  pattern : RegExpSyntax.Literal
  input : Text
  first : Probe
  second : Probe
  third : Probe
  deriving Lean.ToExpr

def run (p : Program) : Option World := do
  let (x,h) ← setup p.pattern
  let t ← inspect x.id p.first h
  let u ← attempt x .test p.input t
  let v ← inspect x.id p.second u
  let b ← attempt x .exec p.input v
  inspect x.id p.third b

def check (p : Program) := (run p).isSome

def Verified (p : Program) : Prop :=
  ∃ x h t v w, Frozen p.pattern x h ∧ Inspected x.id p.first h t ∧
    Threw x .test p.input t t ∧ Inspected x.id p.second t v ∧
    Threw x .exec p.input v v ∧ Inspected x.id p.third v w

theorem executed (ok : run p = some w) : Verified p := by
  unfold run at ok
  obtain ⟨⟨x,h⟩,init,rest⟩ := (Assign.bind_some_iff (x := setup p.pattern)).mp ok
  dsimp only at rest
  obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,test,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,exec,third⟩ := Assign.bind_some_iff.mp rest
  have made := prepared init
  obtain ⟨_,_,_,_,_,_,_,_,_,node⟩ := made
  have a := inspected node first
  have b₁ := threw a.frozen test
  have eq₁ := b₁.unchanged
  subst u
  have c := inspected a.frozen second
  have b₂ := threw c.frozen exec
  have eq₂ := b₂.unchanged
  subst b
  exact ⟨x,h,t,v,w,prepared init,a,b₁,c,b₂,inspected c.frozen third⟩

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some t => exact executed hr

end JsProof.Test262.RegExpFrozen
