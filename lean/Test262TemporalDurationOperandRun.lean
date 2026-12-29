import Test262TemporalDurationOperandSyntax

/-!
The two constructor expressions execute in order. The method receives
the actual argument object. Its internal conversion produces a fresh
duration before arithmetic allocates another object. All earlier inputs
are still readable in the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperand
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalDurationString (Make Stored Ambient Expect Observed Converted allocate make_duration agree observed)

variable {S : Type} {r : Realm} {w t u : World S} {s : Site}
  {d : Duration} {helper : Bool}

inductive Performed (r : Realm) (d : Duration) (w : World S) :
    Action → Payload → ObjectId → ObjectId → World S → Prop where
  | copy {i u j t} :
      Make r w (.duration d) i u → Copy r u d i j t →
      Performed r d w .copy (.duration d) i j t
  | shift {input : Input} {sub x y a v i u b z j t} :
      input.evaluate = some x → input.Valid x →
      Make r w x a v → Make r v (.duration d) i u →
      a ≠ i → Stored r u a x →
      TemporalInvalid.MemberLookup r (Action.shift input sub).site u a →
      TemporalInvalid.Enters (Action.shift input sub).site u a [.object i] →
      Copy r u d i b z → DurationTime.Shift sub d x y → Make r z y j t →
      Stored r t a x → Stored r t b (.duration d) →
      a ≠ j → b ≠ j →
      Performed r d w (.shift input sub) y i j t

theorem objects_differ {a b : ObjectId} (h : a ≠ b) : (.object b : V) ≠ .object a := by
  intro eq
  cases eq
  exact h rfl

structure Runs (strict helper : Bool) (r : Realm) (p : Program) (w t : World S) : Prop where
  harness : p.expected.helper = helper
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.call.site.target
  callable : r.calls r.fn = true
  result : ∃ d x i j, p.arg.evaluate = some (.duration d) ∧ p.arg.Valid (.duration d) ∧
    Performed r d w p.call x i j t ∧ Stored r t i (.duration d) ∧ Stored r t j x ∧
    i ≠ j ∧ (p.identityCheck = true → (.object j : V) ≠ .object i) ∧
    Observed r p.call.site t (.object x) (.object j) p.expected

def Verified (strict helper : Bool) (p : Program) :=
  p.call.site.target.Listed ∧ ∀ {S} (r : Realm) (w : World S), Ambient r p.call.site w →
    ∃ t, Runs strict helper r p w t ∧ w.extendsHeap t

theorem execute {p : Program} (strict : Bool)
    (ambient : Ambient r p.call.site w) (kind : p.expected.helper = helper)
    (val : value p.arg = some d) (ok : passes p.expected d p.call = true) :
    ∃ t, Runs strict helper r p w t ∧ w.extendsHeap t := by
  obtain ⟨found,valid⟩ := duration val
  rcases p with ⟨act,arg,test,diff⟩
  cases act with
  | copy =>
    obtain ⟨i,u,one,input,wu⟩ := make_duration r w (d := d) valid.2.2.2
    obtain ⟨j,t,two⟩ := copied input
    have ext := World.append wu two.growth
    refine ⟨t,⟨kind,ambient.live.resolved strict,ambient.live.callable,
      d,_,i,j,found,valid,.copy one two,two.unchanged,two.result,
      two.distinct,fun _ => objects_differ two.distinct,?_⟩,ext⟩
    exact observed (ambient.keep ext) (.object two.result rfl) ok
  | shift source sub =>
    change passes test d (.shift source sub) = true at ok
    rw [passes] at ok
    cases hit : source.evaluate with
    | none => rw [hit] at ok; cases ok
    | some x =>
      rw [hit] at ok
      change (DurationTime.shift x sub d).any _ = true at ok
      cases step : DurationTime.shift x sub d with
      | none => rw [step] at ok; cases ok
      | some y =>
        rw [step] at ok
        have good := TemporalConstruct.valid hit
        have shift := DurationTime.shifted step
        obtain ⟨a,v,one,input,wv⟩ := allocate r w good.2.2.2
        obtain ⟨i,u,two,operand,vu⟩ := make_duration r v (d := d) valid.2.2.2
        have wu := World.append wv vu
        have saved := input.keep vu
        have ready : Ready r u source.family a := good.2.2.1 ▸ saved.ready
        have member : (Action.shift source sub).site.op.proto = true := by cases sub <;> rfl
        obtain ⟨b,z,copy⟩ := copied operand
        obtain ⟨j,t,made,out,zt⟩ := allocate r z shift.valid
        have ext := World.append (World.append wu copy.growth) zt
        have fresh := disjoint copy.unchanged made
        refine ⟨t,⟨kind,ambient.live.resolved strict,ambient.live.callable,
          d,y,i,j,found,valid,.shift hit good one two (disjoint input two) saved
            (ready.method (ambient.keep wu).live member) (TemporalInvalid.enters ready _)
            copy shift made ((saved.keep copy.growth).keep zt) (copy.result.keep zt)
            (disjoint (saved.keep copy.growth) made) (disjoint copy.result made),
            copy.unchanged.keep zt,out,fresh,fun _ => objects_differ fresh,?_⟩,ext⟩
        exact observed (ambient.keep ext) (.object out (shift.family.trans good.2.2.1)) ok

theorem verified {p : Program} (ok : check helper p = true) (strict : Bool) :
    Verified strict helper p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨listed,kind⟩,pass⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,?_⟩
  intro S r w ready
  cases val : value p.arg with
  | none => rw [val] at pass; cases pass
  | some d =>
    rw [val] at pass
    exact execute strict ready kind val pass

end JsProof.Test262.TemporalDurationOperand
