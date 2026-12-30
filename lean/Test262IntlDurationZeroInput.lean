import Test262IntlDurationPatternInput

/-!
A positive zero and a negative zero are distinct Numbers and distinct property values. Both convert to the same mathematical duration record. Only the positive literal is passed into the public helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationZero
open Values Objects


open Intl.Duration (Axis Store)
open IntlUnboundMethods (ops installed)
open IntlBrand (r)
open IntlDurationPattern (heap target Invoked valid data invoked)
open Intl.Digits.Access (literal)

def number (negative : Bool) : Number :=
  if negative then (Number.ofNat 0).negate else .ofNat 0

def entries (k : Axis) (negative : Bool) := [(k.name,Objects.Value.primitive (.number (number negative)))]

theorem different : (number true).sameValue (number false) = false := by kernel_rfl
theorem zero (b : Bool) : NumberOps.Exact (.number (number b)) 0 := by
  unfold NumberOps.Exact;cases b <;> kernel_rfl

theorem input (k : Axis) (b : Bool) :
    Intl.Duration.evaluate (entries k b) = some ⟨Intl.Duration.order,.ok {}⟩ := by
  cases k <;> cases b <;> kernel_rfl

theorem positive (k : Axis) : Invoked false [(k,0)] := by
  apply invoked
  cases k <;> kernel_rfl

theorem ordinary (k : Axis) :
    data [(k,0)] = entries k false ∧ IntlDurationPattern.direct [(k,0)] = {} := by
  cases k <;> exact ⟨rfl,rfl⟩

def store (k : Axis) (b : Bool) := Intl.Duration.extend (heap false) (entries k b)

structure Formatted (k : Axis) (b : Bool) : Prop where
  own : (literal (entries k b)).own (Intl.Options.field k.name) =
    some (.fresh (.primitive (.number (number b))))
  method : ∀ call, Get call (store k b) 11 (GeneratorMeta.key (target false).name)
    (.object 11) 2 (.normal (.object r.function),store k b)
  brand : ∀ A (next : Intl.Entry.After Unit A),
    let args := [Objects.Value.object (heap false).nodes.length]
    Intl.enter (target false).slots (target false).service.name (.object 11) args
      (store k b) next = next 11 args (store k b)
  input : Intl.Duration.Reached (heap false) (entries k b) ⟨Intl.Duration.order,.ok {}⟩

theorem formatted (k : Axis) (b : Bool) : Formatted k b := by
  have ready := IntlDurationReject.stable (target false)
  have after := ready.allocate (literal (entries k b))
  refine ⟨?_,?_,fun _ next => Intl.accepts ((installed _).branded IntlBrand.empty) next,
    Intl.Duration.reached (input k b) ready.root⟩
  · exact Object.own_put ..
  · exact fun _ => ⟨_,.parent after.receiver rfl rfl (.own after.parent (Object.own_put _ _ _)),.data⟩

end JsProof.Test262.IntlDurationZero
