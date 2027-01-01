import FlowTemporalMatrixCall

/-!
Inner and outer bodies compose independently. Both lexical blocks
start from the script target, with fresh locals. A later inner iteration
sees the evolved world and the same outer bindings.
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

def inner (strict : Bool) (r : Host) (c : Context) (s : Slot) (target : Object)
    (e : Env) (msg : Message) (y : Entry Case) : Plan S :=
  seq (pattern r y.id (y.item.values c)) <|
    choose fun f =>
      before (fun _ _ => Vars strict target (y.item.bindings c) f)
        (call strict r c s e f y.item msg (msg.text s.row.description y.item.largest))

theorem inner_iff : Implements (S:=S) (inner strict r c s target e msg)
    (TemporalMatrix.Inner strict r c s target e msg) := by
  intro y w a t b
  rw [inner,seq_iff]
  constructor
  · rintro ⟨m,l,first,after⟩
    obtain ⟨reads,rfl⟩ := pattern_iff.mp first
    obtain ⟨f,rest⟩ := choose_iff.mp after
    obtain ⟨bound,last⟩ := before_iff.mp rest
    exact ⟨m,f,_,reads,vars_iff.mp bound,call_iff.mp last⟩
  · rintro ⟨m,f,text,reads,bound,last⟩
    have eq := last.text
    subst text
    exact ⟨m,_,pattern_iff.mpr ⟨reads,rfl⟩,choose_iff.mpr ⟨f,
      before_iff.mpr ⟨vars_iff.mpr bound,call_iff.mpr last⟩⟩⟩

def outer (strict : Bool) (r : Host) (c : Context) (target : Object) (msg : Message)
    (y : Entry Slot) : Plan S :=
  choose fun j =>
    seq (spread r y.id y.item.front (y.item.units.map Entry.cell) j) <|
      choose fun e =>
        before (fun _ _ => Vars strict target (y.item.bindings j) e) <|
          see strict e (key "units") (.object j) <|
            loop r j Entry.cell (inner strict r c y.item target e msg) y.item.units

theorem outer_iff : Implements (S:=S) (outer strict r c target msg)
    (TemporalMatrix.Outer strict r c target msg) := by
  intro y w a t b
  rw [outer,choose_iff]
  constructor
  · rintro ⟨j,run⟩
    obtain ⟨m,l,spread,after⟩ := seq_iff.mp run
    obtain ⟨items,rfl⟩ := spread_iff.mp spread
    obtain ⟨e,rest⟩ := choose_iff.mp after
    obtain ⟨block,last⟩ := before_iff.mp rest
    obtain ⟨read,nested⟩ := see_iff.mp last
    exact ⟨j,m,e,items,vars_iff.mp block,read,(loop_iff inner_iff).mp nested⟩
  · rintro ⟨j,m,e,items,block,read,more⟩
    exact ⟨j,seq_iff.mpr ⟨m,_,spread_iff.mpr ⟨items,rfl⟩,choose_iff.mpr ⟨e,
      before_iff.mpr ⟨vars_iff.mpr block,see_iff.mpr ⟨read,(loop_iff inner_iff).mpr more⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalMatrixComposition
