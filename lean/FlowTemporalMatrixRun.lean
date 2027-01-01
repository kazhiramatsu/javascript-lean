import FlowTemporalMatrixDomain

/-!
Run the complete script against one world. This relation keeps the final
store explicit. The legacy predicate hides it behind an existential, so
an exact pointwise theorem comes first, followed by its projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalMatrix (tableName scope allowed)
open TemporalMoveComposition (prepare_iff)
open TemporalDay (Extension)
variable {rows : List (Entry Slot)}

def launch (strict : Bool) (r : Host) (c : Context) (p : TemporalMatrix.Program)
    (f g : Env) (rows : List (Entry Slot)) (i : ObjectId) : Plan S :=
  before (fun _ _ => f.read (.script strict) tableName = none) <|
    seq (literal r (writeRow r c f) p.entries rows i) <|
      before (fun _ _ => Initialize strict f tableName (.object i) g) <|
        see strict g tableName (.object i) <|
          loop r i Entry.cell (outer strict r c g.target p.message) rows

theorem launch_iff :
    Pass (launch strict r c p f g rows i) w a t b ↔
    f.read (.script strict) tableName = none ∧ ∃ u,
      TemporalMatrix.Literal r (TemporalMatrix.WriteRow r c f a S) p.entries w rows i u ∧
      TemporalDay.Initialized (.script strict) f tableName (.object i) g ∧
      g.read (.script strict) tableName = some (.object i) ∧
      TemporalMatrix.Loop r i Entry.cell (TemporalMatrix.Outer strict r c g.target p.message)
        rows u a t b := by
  rw [launch,before_iff,seq_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,l,start,rest⟩
    obtain ⟨built,rfl⟩ := table_iff.mp start
    obtain ⟨init,last⟩ := before_iff.mp rest
    obtain ⟨read,steps⟩ := see_iff.mp last
    exact ⟨u,built,initialize_iff.mp init,read,(loop_iff outer_iff).mp steps⟩
  · rintro ⟨u,built,init,read,steps⟩
    exact ⟨u,_,table_iff.mpr ⟨built,rfl⟩,before_iff.mpr ⟨initialize_iff.mpr init,
      see_iff.mpr ⟨read,(loop_iff outer_iff).mpr steps⟩⟩⟩

def run (strict : Bool) (c : Context) (p : TemporalMatrix.Program) (r : Host) (target : Object) :
    Plan S :=
  capture fun w a =>
    choose fun e =>
      before (fun _ _ => TemporalPlans.Trace
        (TemporalMoveComposition.prepare strict (scope p.declarations)) ⟨target,[]⟩ () e) <|
      choose fun f =>
        after (seq (setup strict r c e p.declarations f)
          (choose fun g => choose fun ys => choose fun i => launch strict r c p f g ys i))
          (fun t b => Extension w a t b)

def Executed (strict : Bool) (c : Context) (p : TemporalMatrix.Program) (r : Host)
    (target : Object) (w : World S) (a : Calendars) (t : World S) (b : Calendars) : Prop :=
  ∃ e f g m slots ys i u, TemporalMove.Prepared strict (scope p.declarations) target e ∧
    TemporalMove.Executes strict r.prior c e w a p.declarations f m slots ∧
    f.read (.script strict) tableName = none ∧
    TemporalMatrix.Literal r (TemporalMatrix.WriteRow r c f slots S) p.entries m ys i u ∧
    TemporalDay.Initialized (.script strict) f tableName (.object i) g ∧
    g.read (.script strict) tableName = some (.object i) ∧
    TemporalMatrix.Loop r i Entry.cell (TemporalMatrix.Outer strict r c g.target p.message)
      ys u slots t b ∧ Extension w a t b

theorem execution_iff (ok : p.declarations.all allowed) :
    Pass (run strict c p r target) w a t b ↔ Executed strict c p r target w a t b := by
  rw [run,capture_iff,choose_iff]
  constructor
  · rintro ⟨e,first⟩
    obtain ⟨prepared,more⟩ := before_iff.mp first
    obtain ⟨f,more⟩ := choose_iff.mp more
    obtain ⟨steps,kept⟩ := after_iff.mp more
    obtain ⟨m,l,prep,next⟩ := seq_iff.mp steps
    obtain ⟨g,next⟩ := choose_iff.mp next
    obtain ⟨ys,next⟩ := choose_iff.mp next
    obtain ⟨i,last⟩ := choose_iff.mp next
    obtain ⟨empty,u,made,init,read,walk⟩ := launch_iff.mp last
    exact ⟨e,f,g,m,l,ys,i,u,prepare_iff.mp prepared,(setup_iff ok).mp prep,
      empty,made,init,read,walk,kept⟩
  · rintro ⟨e,f,g,m,l,ys,i,u,prepared,prep,empty,made,init,read,walk,kept⟩
    exact ⟨e,before_iff.mpr ⟨prepare_iff.mpr prepared,choose_iff.mpr ⟨f,
      after_iff.mpr ⟨seq_iff.mpr ⟨m,l,(setup_iff ok).mpr prep,
        choose_iff.mpr ⟨g,choose_iff.mpr ⟨ys,choose_iff.mpr ⟨i,
          launch_iff.mpr ⟨empty,u,made,init,read,walk⟩⟩⟩⟩⟩,kept⟩⟩⟩⟩

theorem realized_iff (ok : p.declarations.all allowed) :
    (∃ t b, Pass (run strict c p r target) w a t b) ↔
      TemporalMatrix.Realized strict c p r w a target := by
  constructor
  · rintro ⟨t,b,ran⟩
    obtain ⟨e,f,g,m,l,ys,i,u,steps⟩ := (execution_iff ok).mp ran
    exact ⟨e,f,g,m,l,ys,i,u,t,b,steps⟩
  · rintro ⟨e,f,g,m,l,ys,i,u,t,b,steps⟩
    exact ⟨t,b,(execution_iff ok).mpr ⟨e,f,g,m,l,ys,i,u,steps⟩⟩

end JsProof.Test262.TemporalMatrixComposition
