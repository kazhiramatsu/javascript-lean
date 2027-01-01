import FlowTemporalPairGroups

/-!
Link the two duration checks using the same outer bindings and
the world returned by the first group.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

def checks (strict : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (e g : Env) : Plan S :=
  let ym := c.p.kind == .yearMonth
  choose fun i =>
    seq (years strict ym r c s target e i)
      (choose fun j => months strict ym r c s target e g i j)

theorem checks_iff :
    Pass (checks strict r c s target e g) w a t b ↔
      TemporalPair.Checks strict r c s target e w a g t b := by
  unfold checks TemporalPair.Checks
  dsimp only
  rw [choose_iff]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨v,l,first,next⟩ := seq_iff.mp h
    obtain ⟨j,last⟩ := choose_iff.mp next
    obtain ⟨u,decl,read,init,tdz,called,write,obs⟩ := years_iff.mp first
    obtain ⟨m,rest⟩ := months_iff.mp last
    exact ⟨u,i,v,l,m,j,decl,read,init,tdz,called,write,obs,rest⟩
  · rintro ⟨u,i,v,l,m,j,decl,read,init,tdz,called,write,obs,rest⟩
    exact ⟨i,seq_iff.mpr ⟨v,l,years_iff.mpr ⟨u,decl,read,init,tdz,called,write,obs⟩,
      choose_iff.mpr ⟨j,months_iff.mpr ⟨m,rest⟩⟩⟩⟩

end JsProof.Test262.TemporalPairComposition
