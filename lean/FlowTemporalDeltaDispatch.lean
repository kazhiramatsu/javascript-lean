import FlowTemporalDeltaSlots

/-!
For both source syntaxes, obtain the method on the actual receiver,
enter it with the supplied argument vector, and check the two operand
slots. Allocate a fresh duration and re-read its slot before observing
the expected fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalInvalidComposition (member member_step test_step gate gate_step)
variable {next : Code S Unit} {argv : List V}

def dispatch (strict since : Bool) (r : TemporalInvalid.Realm) (a b : Point)
    (i j : ObjectId) : Code S Unit :=
  seq (pair r a b i j) <|
    seq (path strict {} r.root r.fn (site a since).target) <|
      seq (ensure (r.calls r.fn)) <| member r (site a since) i

theorem dispatch_step :
    Runs sys (seq (dispatch strict since r a b i j) next) w () z ↔
    Pair r w a b i j ∧
    TemporalBuiltin.Resolved strict w.heap r.root r.fn (site a since).target ∧
    r.calls r.fn = true ∧ TemporalInvalid.MemberLookup r (site a since) w i ∧
    Runs sys next w () z := by
  have lookup : ∀ {c : Code S Unit}, Runs sys (seq (member r (site a since) i) c) w () z ↔
      TemporalInvalid.MemberLookup r (site a since) w i ∧ Runs sys c w () z := member_step
  rw [← lookup,seq_iff,dispatch]
  constructor
  · rintro ⟨u,h,tail⟩
    obtain ⟨_,p,rest⟩ := seq_iff.mp h
    obtain ⟨ctx,rfl⟩ := pair_iff.mp p
    obtain ⟨got,more⟩ := path_step.mp rest
    obtain ⟨fn,found⟩ := test_step.mp more
    exact ⟨ctx,got,fn,seq_iff.mpr ⟨_,found,tail⟩⟩
  · rintro ⟨ctx,got,fn,tail⟩
    obtain ⟨_,first,last⟩ := seq_iff.mp tail
    exact ⟨_,seq_iff.mpr ⟨_,pair_iff.mpr ⟨ctx,rfl⟩,path_step.mpr ⟨got,test_step.mpr ⟨fn,first⟩⟩⟩,last⟩

def enter (since : Bool) (a b : Point) (i j : ObjectId) (argv : List V)
    (next : Code S Unit) : Code S Unit :=
  seq (gate (site a since) i argv) <|
    seq (stored i a.payload) <| seq (stored j b.payload) next

theorem entry_iff : Runs sys (enter since a b i j argv next) w () z ↔
    TemporalInvalid.Enters (site a since) w i argv ∧
    w.internal i = some a.payload ∧ w.internal j = some b.payload ∧ Runs sys next w () z := by
  rw [enter,gate_step,slot_step,slot_step]

def result (r : TemporalInvalid.Realm) (d : Duration) : Code S Unit :=
  (spawn r ⟨.duration d,0⟩).bind fun k => stored k (.duration d)

def Returned (r : TemporalInvalid.Realm) (d : Duration) (w z : World S) :=
  ∃ k, Created r w ⟨.duration d,0⟩ k z ∧ z.internal k = some (.duration d)

theorem result_iff : Runs sys (result r d) w () z ↔ Returned r d w z := by
  rw [result,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,made,read⟩
    obtain ⟨stored,rfl⟩ := stored_iff.mp read
    exact ⟨_,spawn_iff.mp made,stored⟩
  · rintro ⟨_,made,hit⟩
    exact ⟨_,_,spawn_iff.mpr made,stored_iff.mpr ⟨hit,rfl⟩⟩

def assertDuration (d : Duration) (xs : List Literal) : Code S Unit :=
  seq (ensure (xs.all TemporalAccessorComposition.precise)) <|
    ensure (decide (TemporalHelpers.observe (.duration d) = some (.duration,xs)))

theorem helper_iff : Runs sys (assertDuration d xs) w () t ↔
    TemporalHelpers.Matches (.duration d) .duration xs ∧ w = t := by
  rw [assertDuration,test_step,ensure_iff,decide_eq_true_eq,TemporalAccessorComposition.exact_args]
  constructor
  · rintro ⟨exactNumbers,fields,rfl⟩
    have shape := TemporalHelpers.observed fields
    exact ⟨⟨shape.1,shape.2,exactNumbers,fields⟩,rfl⟩
  · exact fun ⟨ok,same⟩ => ⟨ok.exactNumbers,ok.fields,same⟩

end JsProof.Test262.TemporalDeltaComposition
