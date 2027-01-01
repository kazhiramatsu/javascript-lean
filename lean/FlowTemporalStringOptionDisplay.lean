import FlowTemporalStringOptionBuild

/-!
Extract the displayed result from the source operands. None of these
computations take an expected output. The independent check also
certifies parsing the emitted ISO text back when that case applies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

variable {small : Render.Precision} {value : Payload} {printed : Text} {n : Int}

def render (small : Render.Precision) (m : Mode) (v : Payload) : Option Text :=
  match v with
  | .duration d =>
    (Render.roundTime false m small.measure d).map (Render.durationText small)
  | _ => if small = Render.Precision.auto then Render.encode small v
         else (Rounding.compute m small.measure 0 v).bind (Render.encode small)

theorem render_of (ok : Render.render small m value printed = true) :
    render small m value = some printed := by
  have plain (v : Payload)
      (h : (if small = Render.Precision.auto then Render.checkISO small v printed
       else (Rounding.compute m small.measure 0 v).any
         (fun w => w.valid && Render.checkISO small w printed)) = true) :
      (if small = Render.Precision.auto then Render.encode small v
       else (Rounding.compute m small.measure 0 v).bind (Render.encode small)) = some printed := by
    by_cases auto : small = Render.Precision.auto
    · rw [ite_eq_left auto] at h ⊢
      exact (Render.checkedISO h).ascii
    · rw [ite_eq_right auto] at h ⊢
      cases eq : Rounding.compute m small.measure 0 v <;> rw [eq] at h
      · cases h
      rw [Option.bind_some]
      exact (Render.checkedISO (Bool.and_eq_true_iff.mp h).2).ascii
  cases value
  case duration d =>
    change Render.describe m small d printed = true at ok
    change (Render.roundTime false m small.measure d).map (Render.durationText small) = _
    obtain ⟨_,output⟩ := Bool.and_eq_true_iff.mp ok
    cases h : Render.roundTime false m small.measure d <;> rw [h] at output
    · cases output
    rw [Option.map_some,of_decide_eq_true output]
  all_goals
    dsimp only [Render.render] at ok
    exact plain _ ok

def displayText (p : TemporalStringOption.Program) (m : Mode) (v : Payload) : Option Text :=
  (Render.requested (p.bag.lookup p.reply .smallestUnit)).bind fun small => render small m v

theorem display_of (ok : Render.check (p.bag.lookup p.reply) m value printed = true) :
    displayText p m value = some printed := by
  obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp ok
  unfold displayText
  cases h : Render.requested (p.bag.lookup p.reply .smallestUnit) <;> rw [h] at test
  · cases test
  exact render_of test

def totalValue (a : Point) (u : Text) : Option Int := do
  let d ← TemporalStringOption.duration a
  let unit ← Options.unitName u
  let k ← Rounding.step unit
  return d.normalized / k

theorem total_of (ok : Total a u n) : totalValue a u = some n := by
  obtain ⟨d,unit,k,source,name,step,_,_,_,pos,exact⟩ := ok.source
  have hd : TemporalStringOption.duration a = some d := by
    cases a
    dsimp only at source
    cases source
    rfl
  rw [totalValue,hd,name]
  dsimp only [Bind.bind,Option.bind]
  rw [step]
  dsimp only
  rw [exact,Int.mul_ediv_cancel _ (Int.ne_of_gt pos)]
  rfl

end JsProof.Test262.TemporalStringOptionComposition
