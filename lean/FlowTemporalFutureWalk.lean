import FlowTemporalFutureEntry
import FlowTemporalTypesSamples

/-!
An arbitrary element action in the value-array loop. The indexed read
feeds the action. Length is observed before every visit, including at
exhaustion. Only values actually present require an implementation proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


open Assign (lengthKey indexKey)
open TemporalWorld (slot checked_iff load load_iff)
open TemporalInvalidComposition (read_step)
open TemporalTypes (Walk)
variable {body : V → Code S Unit} {step : TemporalTypes.Action S} {vs xs ys : List V} {value : V}

def visit (body : V → Code S Unit) (i n k : Nat) (value : V) : Code S Unit :=
  seq (slot i lengthKey (.primitive (.number (.ofNat n)))) <|
    seq (ensure (decide (k < n))) <|
      (load i (indexKey k)).bind fun actual =>
        seq (ensure (decide (actual = value))) (body actual)

theorem visit_iff (ok : ∀ {w t}, Runs sys (body value) w () t ↔ step value w t) :
    Runs sys (visit body i n k value) w () t ↔
      IntrinsicOwn.Reads w.heap i lengthKey (.primitive (.number (.ofNat n))) ∧ k < n ∧
      IntrinsicOwn.Reads w.heap i (indexKey k) value ∧ step value w t := by
  rw [visit,read_step,test_step,decide_eq_true_eq,Runs.bind_iff]
  constructor
  · rintro ⟨size,bound,_,_,got,tail⟩
    obtain ⟨seen,rfl⟩ := load_iff.mp got
    obtain ⟨eq,ran⟩ := test_step.mp tail
    cases of_decide_eq_true eq
    exact ⟨size,bound,seen,ok.mp ran⟩
  · rintro ⟨size,bound,seen,ran⟩
    exact ⟨size,bound,_,_,load_iff.mpr ⟨seen,rfl⟩,test_step.mpr ⟨decide_eq_true rfl,ok.mpr ran⟩⟩

def walk (body : V → Code S Unit) (i n : Nat) : Nat → List V → Code S Unit
  | k,[] => seq (slot i lengthKey (.primitive (.number (.ofNat n)))) (ensure (decide (k = n)))
  | k,v::vs => seq (visit body i n k v) (walk body i n (k+1) vs)

theorem walk_iff (ok : ∀ v ∈ vs, ∀ {w t}, Runs sys (body v) w () t ↔ step v w t) :
    Runs sys (walk body i n k vs) w () t ↔ Walk step i n w k vs t := by
  induction vs generalizing k w with
  | nil =>
    rw [walk,read_step,ensure_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨read,rfl,rfl⟩; exact .done read
    · intro run; cases run with | done read => exact ⟨read,rfl,rfl⟩
  | cons v vs ih =>
    rw [walk,seq_iff]
    have each := fun {w t : World S} =>
      @visit_iff S w t sys i k n body step v (ok v (.head vs))
    constructor
    · rintro ⟨_,first,last⟩
      obtain ⟨read,lt,seen,got⟩ := each.mp first
      exact .more read lt seen got ((ih fun x hx => ok x (.tail _ hx)).mp last)
    · intro run
      cases run with
      | more read lt seen got last =>
        exact ⟨_,each.mpr ⟨read,lt,seen,got⟩,(ih fun x hx => ok x (.tail _ hx)).mpr last⟩

end JsProof.Test262.TemporalFutureComposition
