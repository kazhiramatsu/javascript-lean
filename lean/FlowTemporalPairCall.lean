import FlowTemporalPairResult
import FlowTemporalDistanceAllocation

/-!
Read both operands with prototype resolution between them. The
reverse shift checks recovery and the year-month restriction after
the observed duration result.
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

open TemporalPair
open TemporalDistance (method)
open TemporalMatrixComposition (recover recover_iff)
variable {unit : Text}

def call (strict first ym : Bool) (r : Host) (c : Context) (s : Slot) (outer : Env)
    (unit : Text) (x : Sample) (e f : Env) (i : ObjectId) : Plan S :=
  see strict outer (key "one") (.object s.left) <|
  probe s.left (key (method c.sub)) (.object (r.member c.sub)) <|
  resolve strict r.root (r.member c.sub) (.method c.p.kind.family.name true (method c.sub)) <|
  before (fun _ _ => r.calls (r.member c.sub) = true) <|
  see strict outer (key "two") (.object s.right) <|
  seq (result strict first ym r c s unit x e f i) <|
    after (recover c.p s.first s.second x.amount c.sub)
      fun _ _ => c.p.kind = .yearMonth → x.amount.days = 0 ∧ x.amount.weeks = 0

theorem call_iff :
    Pass (call strict first ym r c s outer unit x e f i) w a t b ↔
      Called strict r c s outer w a unit x i t b ∧
      Locals.write strict first e (key "result") (.object i) = some f ∧
      Locals.Reads strict ym f x i := by
  rw [call,see_iff,probe_iff,resolve_iff,before_iff,see_iff,seq_iff]
  constructor
  · rintro ⟨one,lookup,resolved,fn,two,u,l,ran,last⟩
    obtain ⟨back,month⟩ := after_iff.mp last
    obtain ⟨inverse,rfl,rfl⟩ := recover_iff.mp back
    obtain ⟨returned,made,write,read⟩ := result_iff.mp ran
    exact ⟨⟨one,lookup,resolved,fn,two,returned,made,inverse,month⟩,write,read⟩
  · rintro ⟨⟨one,lookup,resolved,fn,two,returned,made,back,month⟩,write,read⟩
    exact ⟨one,lookup,resolved,fn,two,t,b,result_iff.mpr ⟨returned,made,write,read⟩,
      after_iff.mpr ⟨recover_iff.mpr ⟨back,rfl,rfl⟩,month⟩⟩

theorem call_image
    (h : Pass (call strict first ym r c s outer unit x e f i) w a t b) :
    TemporalDistanceComposition.output r c (x.call unit) s.second x.amount w a = some (t,b) ∧
      t.heap.nodes.length = i+1 := by
  have run := (call_iff.mp h).1
  exact ⟨TemporalDistanceComposition.output_exact run.call,(span_iff run.call).mp run.duration⟩

end JsProof.Test262.TemporalPairComposition
