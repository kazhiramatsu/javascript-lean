import JSourceCopyPrefix

/-! A successful transfer from a primitive string must first evaluate
    the offset, inspect the target, and box the source. Preserve the
    intermediate heap returned by offset conversion. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)


variable {S : Type} {ctx : Context} {ops : Ops S} {h t z : Heap S}
  {dst : ObjectId} {offset : Option Nat} {str : Text}

structure StringCopy.Opening (S : Type) where
  dst : ObjectId
  number : Number
  before : Heap S
  offset : Option Nat
  limit : Info
  src : ObjectId
  boxed : Heap S

structure StringCopy.Opened (ctx : Context) (ops : Ops S) (h : Heap S)
    (d : StringCopy.Opening S) : Prop where
  brand : typed ops.has ctx.receiver = some d.dst
  convert : ops.toNumber h ctx.offset = some (.normal d.number,d.before)
  index : displacement d.dst (truncate d.number) = .target d.dst d.offset
  inspect : ops.info d.before d.dst = some d.limit
  ordinary : typed ops.has ctx.source = none
  box : ops.box d.before ctx.source = some (.normal d.src,d.boxed)

theorem StringCopy.displaced {x : Number}
    (run : StringCopy.Done ctx ops h (displacement dst (truncate x)) z) :
    ∃ start, displacement dst (truncate x) = .target dst start ∧
      StringCopy.Done ctx ops h (.target dst start) z := by
  cases eq : truncate x with
  | negInfinity => rw [eq] at run; cases (StringCopy.finished run).1
  | negative _ => rw [eq] at run; cases (StringCopy.finished run).1
  | natural i => rw [eq] at run; exact ⟨some i,rfl,run⟩
  | posInfinity => rw [eq] at run; exact ⟨none,rfl,run⟩

theorem StringCopy.target (run : StringCopy.Done ctx ops h (.target dst offset) z) :
    ∃ limit, ops.info h dst = some limit ∧
      StringCopy.Done ctx ops h (.source dst limit offset) z := by
  cases eq : ops.info h dst with
  | none =>
    have step : action ctx ops h (.target dst offset) = .jump (.stop .target .typeError) := by
      rw [action,eq]
    cases (StringCopy.finished (StringCopy.jump rfl step run)).1
  | some limit =>
    exact ⟨limit,rfl,StringCopy.jump rfl (by rw [action,eq]) run⟩

theorem StringCopy.opened (ordinary : typed ops.has ctx.source = none)
    (run : StringCopy.Done ctx ops h .start z) :
    ∃ d : StringCopy.Opening S, StringCopy.Opened ctx ops h d ∧
      StringCopy.Done ctx ops d.boxed (.getLength d.dst d.limit d.offset d.src) z := by
  cases brand : typed ops.has ctx.receiver with
  | none =>
    have step : action ctx ops h .start = .jump (.stop .require .typeError) := by
      rw [action,brand]
    cases (StringCopy.finished (StringCopy.jump rfl step run)).1
  | some dst =>
    have offset : StringCopy.Done ctx ops h (.offset dst) z :=
      StringCopy.jump rfl (by rw [action,brand]) run
    obtain ⟨x,t,convert,rest⟩ := StringCopy.performed (op := .number ctx.offset)
      (phase := .offset) (k := fun n => displacement dst (truncate n)) rfl rfl offset
    obtain ⟨start,location,rest⟩ := StringCopy.displaced rest
    obtain ⟨limit,live,rest⟩ := StringCopy.target rest
    have step : action ctx ops t (.source dst limit start) =
        .perform (.box ctx.source) .box (.getLength dst limit start) := by
      rw [action,dispatch,ordinary]
    obtain ⟨src,u,box,rest⟩ := StringCopy.performed rfl step rest
    exact ⟨⟨dst,x,t,start,limit,src,u⟩,⟨brand,convert,location,live,ordinary,box⟩,rest⟩

theorem StringCopy.Opened.prepend {d : StringCopy.Opening S}
    (openings : StringCopy.Opened ctx ops h d)
    (tail : StringCopy.Done ctx ops d.boxed (.getLength d.dst d.limit d.offset d.src) z) :
    StringCopy.Done ctx ops h .start z := by
  apply Runs.next (t := h) (q := .offset d.dst)
  · rw [Step,action,openings.brand]; exact ⟨rfl,rfl⟩
  apply Runs.next (t := d.before) (q := .target d.dst d.offset)
  · exact ⟨.normal d.number,openings.convert,openings.index.symm⟩
  apply Runs.next (t := d.before) (q := .source d.dst d.limit d.offset)
  · rw [Step,action,openings.inspect]; exact ⟨rfl,rfl⟩
  apply Runs.next _ tail
  rw [Step,action,dispatch,openings.ordinary]
  exact ⟨.normal d.src,openings.box,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.displaced
#print axioms JsProof.JSCert.Source.StringCopy.target
#print axioms JsProof.JSCert.Source.StringCopy.opened
#print axioms JsProof.JSCert.Source.StringCopy.Opened.prepend
