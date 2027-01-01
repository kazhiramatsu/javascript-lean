import FlowTemporalWrongOptions

/-!
Destructure each argument/label tuple from the current array. The same
argument reaches every direct attempt and, if present, all three nested
option calls. The option loop starts in the world after the final
direct assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalWorld (slot load load_iff)
open TemporalFutureComposition (Growth add exception)
open Assign (lengthKey indexKey)

def unpack : V → Code S (V × Text)
  | .object i =>
    seq (slot i lengthKey (GeneratorMeta.num 2)) <|
      (load i (indexKey 0)).bind fun value =>
        (load i (indexKey 1)).bind fun
        | .primitive (.text text) => .done (value,text)
        | _ => .blocked "expected a text label"
  | _ => .blocked "expected an argument and label"

theorem unpack_iff :
    Runs sys (unpack x) w (v,label) t ↔ TemporalCalendar.Open w v (some label) x ∧ w = t := by
  constructor
  · intro run
    cases x with
    | object i =>
      obtain ⟨len,tail⟩ := read_step.mp run
      obtain ⟨value,_,first,rest⟩ := Runs.bind_iff.mp tail
      obtain ⟨seen,rfl⟩ := load_iff.mp first
      obtain ⟨tag,_,second,done⟩ := Runs.bind_iff.mp rest
      obtain ⟨name,rfl⟩ := load_iff.mp second
      cases tag with
      | primitive d =>
        cases d with
        | text => cases done; exact ⟨.paired len seen name,rfl⟩
        | _ => cases done
      | _ => cases done
    | _ => cases run
  · rintro ⟨ok,rfl⟩
    cases ok with
    | paired len value name =>
      exact read_step.mpr ⟨len,Runs.bind_iff.mpr ⟨_,_,load_iff.mpr ⟨value,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,load_iff.mpr ⟨name,rfl⟩,.done⟩⟩⟩

def attempts (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (i : ObjectId) (dynamic : Bool) (v : V) (xs : List Attempt) : Code S Unit :=
  Flow.Series.compile (call strict r e p i dynamic v) xs

theorem attempts_iff : Runs sys (attempts strict r e p i dynamic v xs) w () t ↔
    TemporalInfinity.Sequence (Call strict r e p i dynamic v) xs w t :=
  TemporalTables.sequence_iff (fun {_ _ _ _} => call_iff)

theorem attempts_append :
    Trace (attempts strict r e p i dynamic v (xs ++ ys)) w () t ↔
    ∃ u, Trace (attempts strict r e p i dynamic v xs) w () u ∧
      Trace (attempts strict r e p i dynamic v ys) u () t := TemporalTables.sequence_append

def body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (i fn : ObjectId) (dynamic : Bool) (g : Group) (x : V) : Code S Unit :=
  (unpack x).bind fun (v,_) =>
    seq (attempts strict r e p i dynamic v g.attempts) (optional strict r e p fn dynamic g.withOptions v)

theorem body_iff :
    Runs sys (body strict r e p i fn dynamic g x) w () t ↔ Body strict r e p i fn dynamic g x w t := by
  rw [body,Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,label⟩,_,got,tail⟩
    obtain ⟨opened,rfl⟩ := unpack_iff.mp got
    obtain ⟨u,start,last⟩ := seq_iff.mp tail
    exact ⟨v,label,u,opened,attempts_iff.mp start,optional_iff.mp last⟩
  · rintro ⟨v,label,u,opened,start,last⟩
    exact ⟨(v,label),_,unpack_iff.mpr ⟨opened,rfl⟩,
      seq_iff.mpr ⟨u,attempts_iff.mpr start,optional_iff.mpr last⟩⟩

def cost (g : Group) :=
  TemporalNumericComposition.sum g.attempts + if g.withOptions then 6 else 0

theorem body_growth (ok : Body strict r e p i fn dynamic g x w t) :
    Growth w t (cost g) 0 := by
  obtain ⟨v,_,u,_,direct,extra⟩ := ok
  refine add (TemporalNumericComposition.series_growth (pos:=0) ?_ direct) (optional_growth extra)
  intro a w t step
  obtain ⟨_,_,entry,_,caught⟩ := step
  exact add (TemporalNumericComposition.entry_growth entry) (exception caught)

end JsProof.Test262.TemporalWrongComposition
