import Test262IntlDurationZeroInput

/-!
The no-padding branch is checked for every computed key. The opposite data choice forces numeric minutes and seconds, so the empty-auto assertion cannot be inferred from display alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationZero
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open Styles (text displayName Slots)
open IntlDurationStyles (Success object Bag)

def options (k : Axis) (always : Bool) : Bag :=
  some [(displayName k,text (if always then "always" else "auto"))]

def slots (k : Axis) (always : Bool) : Slots :=
  ⟨.short,Styles.ordered.map (fun a =>
    (a,⟨.short,if always && a == k then .always else .auto⟩)),none⟩

theorem computed (k : Axis) : ascii k.name ++ ascii "Display" = ascii (displayName k) := by
  cases k <;> kernel_rfl

theorem configured (k : Axis) (always : Bool) :
    Styles.resolve (object (options k always)) false =
      some ⟨Intl.Options.names .duration,.ok (slots k always)⟩ := by
  cases always <;> cases k <;> kernel_rfl

theorem setup (k always) : Success .en (options k always) false (slots k always) :=
  IntlDurationStyles.success .en (configured k always) rfl

theorem noClock (k always) : clocked (slots k always) Styles.ordered = false := by
  cases always <;> cases k <;> kernel_rfl

def expected (k : Axis) (always : Bool) : Plan :=
  let n : NumberCall := ⟨ascii (singular k),.short,0,false,false,none⟩
  ⟨.short,if always then [[.number n]] else []⟩

theorem shown (k always) (seps) :
    Spec.build seps (slots k always) {} = expected k always := by
  rw [Spec.build,Render.ordinary (noClock k always) seps colon]
  cases always <;> cases k <;> kernel_rfl

theorem helper (k : Axis) : Render.check (slots k true) {} = true := by
  cases k <;> kernel_rfl

theorem hidden (k : Axis) (e : Environment) (seps) :
    render (Spec.parts e (Spec.build seps (slots k false) {})) = [] := by
  rw [shown]
  rfl

end JsProof.Test262.IntlDurationZero
