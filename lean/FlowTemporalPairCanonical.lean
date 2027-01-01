import FlowTemporalPairRun
import FlowTemporalPairTable
import FlowTemporalPairTraverse
import FlowTemporalTraverseHistory

/-!
An input-only representative of the output. Its computation does
not need a candidate heap, loop witnesses or a derivation. The theorem
uses validation of the declarations and row arithmetic to show that this
representative is realized by the instruction plans.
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

open TemporalMatrix (scope tableName)
open TemporalTraversal (declareImage declared_iff opened history)
open TemporalWrapComposition (concrete)
open TemporalPair (Full)
open TemporalDay (same)

def canonical (strict : Bool) (r : Host) (c : Context) (p : TemporalPair.Program)
    (target : Object) (w : World S) (a : Calendars) :
    Option (TemporalDistanceComposition.Image S) := do
  let e ← declareImage strict target (scope p.declarations)
  let st ← TemporalMove.run c {} p.declarations
  let (f,m,l) ← concrete r c {} e w a p.declarations
  let (ys,i,u) ← tableImage strict r c f st p.entries m
  let g ← f.initialize tableName (.object i)
  let (t,b) ← opened r Entry.cell (turn r c) ys u l
  return (g,t,b)

theorem canonical_result (strict : Bool) (ok : TemporalPair.verify c p)
    (live : Full r c.p w) (a : Calendars) (target : Object) :
    ∃ g t b, canonical strict r c p target w a = some (g,t,b) ∧
      Pass (run strict c p r target) w a t b ∧ Executed strict c p r target w a t b := by
  obtain ⟨safe,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre,_⟩ := Bool.and_eq_true_iff.mp safe
  obtain ⟨names,size⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨only,sep⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨e,start,sc⟩ := TemporalMove.setup strict target sep (by
    intro bad
    rw [TemporalMatrix.noHoist only] at bad
    contradiction)
  have initial : TemporalMove.State r.prior c {} e w a :=
    ⟨live.ready.live.before,by intro q y h;cases h⟩
  split at hit
  · next st work =>
    obtain ⟨f,m,l,img,steps,wm,state,pending⟩ := history (r:=r) strict only initial sc work
    obtain ⟨ys,i,u,table,built,mu,arr,present⟩ := table_exact strict state hit (of_decide_eq_true size)
    obtain ⟨g,init,_⟩ := pending.start (.script strict) (.object i)
    have wu := wm.trans (same mu l)
    obtain ⟨t,b,last,walk,ut⟩ := traverse strict g.target (live.keep wu.kept) present arr
    have launchOK : Pass (launch strict r c p f g ys i) m l t b :=
      before_iff.mpr ⟨init.tdz,seq_iff.mpr ⟨u,l,built,before_iff.mpr
        ⟨initialize_iff.mpr init,see_iff.mpr ⟨(init.now.read _).1,walk⟩⟩⟩⟩
    have ran : Pass (run strict c p r target) w a t b :=
      capture_iff.mpr <| choose_iff.mpr ⟨e,before_iff.mpr
        ⟨TemporalMoveComposition.prepare_iff.mpr start,choose_iff.mpr
        ⟨f,after_iff.mpr ⟨seq_iff.mpr ⟨m,l,steps,choose_iff.mpr ⟨g,choose_iff.mpr
          ⟨ys,choose_iff.mpr ⟨i,launchOK⟩⟩⟩⟩,wu.trans ut⟩⟩⟩⟩
    refine ⟨g,t,b,?_,ran,(execution_iff only).mp ran⟩
    exact Assign.bind_some_iff.mpr ⟨e,declared_iff.mpr start,Assign.bind_some_iff.mpr
      ⟨st,work,Assign.bind_some_iff.mpr ⟨_,img,Assign.bind_some_iff.mpr
        ⟨_,table,Assign.bind_some_iff.mpr ⟨_,init.init,Assign.bind_some_iff.mpr ⟨_,last,rfl⟩⟩⟩⟩⟩⟩
  · contradiction

end JsProof.Test262.TemporalPairComposition
