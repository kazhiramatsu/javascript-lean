import Test262UsingShadowLoop

/-!
Binding selection is independent of the assertion operands. Prove that a successful pair comparison identifies the original lexical constant, not merely another object with an identical disposal method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingShadow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open UsingRun (Ticket)
open UsingOrder (hint success Succeeded)

theorem name_injective {ids : Slots ObjectId} (d : distinct ids) {a b : Name}
    (same : ids.select a = ids.select b) : a = b := by
  obtain ⟨xy,xu,xv,yu,yv,uv⟩ := d
  cases a <;> cases b <;> first
    | rfl
    | exact False.elim (xy same)
    | exact False.elim (xu same)
    | exact False.elim (xv same)
    | exact False.elim (yu same)
    | exact False.elim (yv same)
    | exact False.elim (uv same)
    | exact False.elim (xy same.symm)
    | exact False.elim (xu same.symm)
    | exact False.elim (xv same.symm)
    | exact False.elim (yu same.symm)
    | exact False.elim (yv same.symm)
    | exact False.elim (uv same.symm)

def run (p : Program) : Option Frame := do
  let (ids,f) ← setup p.async
  let (items,t) ← enter p.async (values ids p.assigned) f
  leave p.async (values ids p.expect) items t

def Executed (p : Program) (out : Frame) : Prop :=
  ∃ ids f items t, Created p.async ids f ∧
    Entered p.async (values ids p.assigned) f items t ∧
    Left p.async (values ids p.expect) items t out

theorem executed {p out} (ok : run p = some out) : Executed p out := by
  obtain ⟨⟨ids,f⟩,first,rest⟩ := unpack ok
  obtain ⟨⟨items,t⟩,start,last⟩ := unpack rest
  exact ⟨ids,f,items,t,created first,entered start,left last⟩

theorem Executed.names {p out} (ok : Executed p out) : p.assigned = p.expect := by
  obtain ⟨ids,f,items,t,ready,entered,done⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,d⟩ := ready
  obtain ⟨_,_,_,_,ox,oy,_,ix,_,iy⟩ := entered.trace
  obtain ⟨_,_,_,inner,_,_,_,_,outer,_⟩ := done
  have a : p.assigned.outerX = p.expect.outerX := name_injective d (ox.2.1.symm.trans outer.1)
  have b : p.assigned.outerY = p.expect.outerY := name_injective d (oy.2.1.symm.trans outer.2)
  have c : p.assigned.innerX = p.expect.innerX := name_injective d (ix.2.1.symm.trans inner.1)
  have e : p.assigned.innerY = p.expect.innerY := name_injective d (iy.2.1.symm.trans inner.2)
  change Slots.mk p.assigned.outerX p.assigned.outerY p.assigned.innerX p.assigned.innerY = _
  rw [a,b,c,e]

def verify (helpers : Bool) (p : Program) :=
  decide (p.async = helpers) && (run p).any (fun t => success p.async t.heap)

structure Passed (helpers : Bool) (p : Program) : Prop where
  harness : p.async = helpers
  identities : p.assigned = p.expect
  check : ∃ out, Executed p out ∧ Succeeded p.async out.heap

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some t =>
    rw [r] at check
    exact ⟨same,(executed r).names,t,executed r,UsingOrder.succeeded check⟩

end JsProof.Test262.UsingShadow
