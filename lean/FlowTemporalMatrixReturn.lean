import FlowTemporalMatrixArithmetic
import FlowTemporalDenseCheck

/-!
The receiver brand check sees the newly allocated options object.
The argument copy precedes access to that object. A fresh duration
becomes visible before the helper reads the returned fields.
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

open TemporalDistance (request Call Checked Returns)
variable {x y : DateValue} {d : Shift.Amount} {call : Call}

def admitted (r : Host) (c : Context) (w : World S) (a : Calendars) (i j opt : ObjectId)
    (x y : DateValue) : Prop :=
  w.internal opt = none ∧ At r.host c.p x w a i ∧ At r.host c.p y w a j ∧
    ∀ cont : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter w.slots (.require c.p.kind.family) (.object i) [.object j,.object opt] w.heap cont =
      cont i [.object j,.object opt] w.heap

def compute (r : Host) (c : Context) (x y : DateValue) (opt : ObjectId)
    (call : Call) (d : Shift.Amount) : Plan S :=
  seq (argument r c y) <|
    choose fun unit =>
      seq (options opt c.p.kind.family call.largest unit) <|
        seq (distance c x y unit d) (finish r d)

theorem compute_iff {opt : ObjectId} :
    Pass (compute r c x y opt call d) w a t b ↔
    ∃ id u unit result, TemporalDistance.Copy r c y w a id u b ∧
      Checked u opt c.p.kind.family call.largest unit ∧
      Difference.Result c.p.system c.p.kind c.sub x y unit d ∧
      TemporalBoundary.NewSpan r.prior d u result t ∧ TemporalBoundary.Span r.prior d t result := by
  rw [compute,seq_iff]
  constructor
  · rintro ⟨u,l,copy,tail⟩
    obtain ⟨id,new⟩ := argument_iff.mp copy
    obtain ⟨unit,rest⟩ := choose_iff.mp tail
    obtain ⟨m,h,reads,final⟩ := seq_iff.mp rest
    obtain ⟨seen,rfl,rfl⟩ := options_iff.mp reads
    obtain ⟨z,g,math,last⟩ := seq_iff.mp final
    obtain ⟨delta,rfl,rfl⟩ := distance_iff.mp math
    obtain ⟨⟨result,made,span⟩,rfl⟩ := finish_iff.mp last
    exact ⟨id,_,unit,result,new,seen,delta,made,span⟩
  · rintro ⟨id,u,unit,result,new,seen,delta,made,span⟩
    exact ⟨u,b,argument_iff.mpr ⟨id,new⟩,choose_iff.mpr ⟨unit,
      seq_iff.mpr ⟨u,b,options_iff.mpr ⟨seen,rfl,rfl⟩,seq_iff.mpr
        ⟨u,b,distance_iff.mpr ⟨delta,rfl,rfl⟩,finish_iff.mpr ⟨⟨result,made,span⟩,rfl⟩⟩⟩⟩⟩

def raw (r : Host) (c : Context) (i j : ObjectId) (x y : DateValue)
    (call : Call) (d : Shift.Amount) : Plan S :=
  capture fun w _ =>
    let opt := w.heap.nodes.length
    before (fun _ _ => w.heap.node opt = none) <|
      seq (push (request.bag r.base call.largest) opt) <|
        before (fun u l => admitted r c u l i j opt x y) <|
          after (compute r c x y opt call d) fun t b =>
            At r.host c.p x t b i ∧ At r.host c.p y t b j

def invoke (r : Host) (c : Context) (i j : ObjectId) (x y : DateValue)
    (call : Call) (d : Shift.Amount) : Plan S :=
  TemporalDense.compare (raw r c i j x y call d) d.duration call.args

theorem invoke_iff :
    Pass (invoke r c i j x y call d) w a t b ↔ Returns r c i j x y w a call d t b := by
  rw [invoke,compare_iff,raw,capture_iff]
  dsimp only
  rw [before_iff,seq_iff]
  constructor
  · rintro ⟨⟨fresh,m,l,op,last⟩,observed⟩
    obtain ⟨_,eq,rfl⟩ := push_iff.mp op
    obtain ⟨⟨blank,one,two,entered⟩,rest⟩ := before_iff.mp last
    obtain ⟨run,kept⟩ := after_iff.mp rest
    obtain ⟨id,u,unit,result,steps⟩ := compute_iff.mp run
    exact ⟨⟨_,m,id,u,unit,result,rfl,eq,fresh,blank,one,two,entered,steps⟩,observed,kept⟩
  · rintro ⟨⟨opt,m,id,u,unit,result,rfl,eq,fresh,blank,one,two,entered,steps⟩,observed,kept⟩
    exact ⟨⟨fresh,m,_,push_iff.mpr ⟨rfl,eq,rfl⟩,before_iff.mpr ⟨⟨blank,one,two,entered⟩,
      after_iff.mpr ⟨compute_iff.mpr ⟨id,u,unit,result,steps⟩,kept⟩⟩⟩,observed⟩

end JsProof.Test262.TemporalMatrixComposition
