import FlowTemporalPrecisionInitialize

/-!
Resolve a name in the local list and read the payload at the actual
object identifier. A comparison recovers both zero-offset points from
the heap. Shadowed identifiers cannot select a later entry in the list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalInvalidComposition (test_step)
variable {x y : String}

def load (loc : Env ObjectId) (x : String) : Code S (ObjectId × Point) :=
  match TemporalPrecision.get x loc with
  | none => .blocked "unknown Temporal binding"
  | some i => .read fun w =>
    match w.internal i with
    | none => .blocked "missing Temporal payload"
    | some value => .done (i,⟨value,0⟩)

def Found (w : World S) (loc : Env ObjectId) (x : String) (i : ObjectId) (a : Point) :=
  TemporalPrecision.get x loc = some i ∧ w.internal i = some a.payload ∧ a.offset = 0

theorem load_iff :
    Flow.Runs sys (load loc x) w (i,a) t ↔ Found w loc x i a ∧ w = t := by
  rw [load]
  constructor
  · intro run
    cases eq : TemporalPrecision.get x loc with
    | none => rw [eq] at run; cases run
    | some id =>
      rw [eq,Flow.Runs.read_iff] at run
      cases hit : w.internal id <;> rw [hit] at run <;> cases run
      exact ⟨⟨eq,hit,rfl⟩,rfl⟩
  · rcases a with ⟨value,offset⟩
    rintro ⟨⟨eq,hit,zero⟩,rfl⟩
    change offset = 0 at zero
    cases zero
    rw [eq,Flow.Runs.read_iff,hit]
    exact .done

theorem newest (run : Flow.Runs sys (load ((x,j)::loc) x) w (i,a) t) : j = i := by
  have h := (load_iff.mp run).1.1
  rw [TemporalPrecision.get,ite_eq_left rfl] at h
  exact Option.some.inj h

def matchesSite (ctx : Context) (a : Point) (q : Query) :=
  decide (a.payload.family = ctx.family ∧ q.since = ctx.since)

theorem site_iff : matchesSite ctx a q = true ↔ site a q.since = ctx.site := by
  rw [matchesSite,decide_eq_true_eq,TemporalDelta.site,Context.site,TemporalInvalid.Site.mk.injEq]
  apply and_congr_right'
  cases q.since <;> cases ctx.since <;> decide

def invoke (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) (x y : String) (q : Query) : Code S Unit :=
  (load loc x).bind fun left =>
    (load loc y).bind fun right =>
      seq (ensure (decide (q.expect.helperBit = ctx.helper))) <|
        seq (ensure (matchesSite ctx left.2 q)) <|
          method strict r fn left.2 right.2 left.1 right.1 q

def Invoked (strict : Bool) (ctx : Context) (r : TemporalInvalid.Realm)
    (fn : ObjectId) (loc : Env ObjectId) (x y : String) (q : Query) (w t : World S) :=
  ∃ i j a b, TemporalPrecision.get x loc = some i ∧ TemporalPrecision.get y loc = some j ∧
    q.expect.helperBit = ctx.helper ∧ site a q.since = ctx.site ∧ Call strict r fn a b i j q w t

theorem invoke_iff : Flow.Runs sys (invoke strict ctx r fn loc x y q) w () t ↔
    Invoked strict ctx r fn loc x y q w t := by
  rw [invoke,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,a⟩,_,first,tail⟩
    obtain ⟨left,rfl⟩ := load_iff.mp first
    obtain ⟨⟨j,b⟩,_,second,body⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨right,rfl⟩ := load_iff.mp second
    rw [test_step,decide_eq_true_eq,test_step,site_iff,call_iff] at body
    exact ⟨i,j,a,b,left.1,right.1,body⟩
  · rintro ⟨i,j,a,b,left,right,helper,site,called⟩
    have h := called.held
    exact ⟨(i,a),w,load_iff.mpr ⟨⟨left,h.left.slot,h.global.1⟩,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(j,b),w,load_iff.mpr ⟨⟨right,h.right.slot,h.global.2⟩,rfl⟩,
        test_step.mpr ⟨decide_eq_true helper,test_step.mpr ⟨site_iff.mpr site,call_iff.mpr called⟩⟩⟩⟩

end JsProof.Test262.TemporalPrecisionComposition
