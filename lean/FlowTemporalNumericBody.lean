import FlowTemporalNumericCall
import FlowTemporalTablesChoice

/-!
Each numeric element shadows an optional outer binding until the body
has completed. Resolve the local value for the calls and observe the
outer binding again after the last assertion. Attempts can be split
at any boundary while retaining the same argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalTables (Implements sequence_iff sequence_append preserves_series)

theorem calls : Implements (S:=S) (call strict r e s i x) (Call strict r e s i x) :=
  fun {_ _ _ _} => call_iff

def attempts (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site)
    (i : ObjectId) (x : V) (xs : List Attempt) : Code S Unit :=
  Flow.Series.compile (call strict r e s i x) xs

theorem attempts_iff :
    Runs sys (attempts strict r e s i x xs) w () t ↔
      TemporalInfinity.Sequence (Call strict r e s i x) xs w t := sequence_iff calls

theorem append :
    Trace (attempts strict r e s i x (xs ++ ys)) w () t ↔
    ∃ u, Trace (attempts strict r e s i x xs) w () u ∧ Trace (attempts strict r e s i x ys) u () t :=
  sequence_append

theorem number_iff : isNumber x = true ↔ ∃ n, x = number n := by
  constructor
  · intro ok
    cases x with
    | primitive d =>
      cases d with
      | number n => exact ⟨n,rfl⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,rfl⟩
    rfl

def body (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : TemporalNumeric.Program) (i : ObjectId) (x : V) : Code S Unit :=
  match resolve p.outer (some x) with
  | none => .blocked "missing numeric loop binding"
  | some localValue =>
    seq (ensure (isNumber localValue)) <|
      seq (attempts strict r e p.site i localValue p.attempts)
        (ensure (decide (resolve p.outer none = p.outer.map number)))

theorem body_iff :
    Runs sys (body strict r e p i x) w () t ↔ Body strict r e p i x w t := by
  rw [body,(shadows p.outer x).1]
  dsimp only
  rw [test_step,number_iff,seq_iff]
  constructor
  · rintro ⟨number,_,run,after⟩
    obtain ⟨outside,rfl⟩ := ensure_iff.mp after
    exact ⟨number,(shadows _ _).1,attempts_iff.mp run,of_decide_eq_true outside⟩
  · rintro ⟨number,_,all,endScope⟩
    exact ⟨number,t,attempts_iff.mpr all,ensure_iff.mpr ⟨decide_eq_true endScope,rfl⟩⟩

theorem body_frame (ok : Body strict r e p i x w t) : w.extendsHeap t :=
  preserves_series call_frame ok.2.2.1

end JsProof.Test262.TemporalNumericComposition
