import FlowTemporalYearProgram
import FlowTemporalTextEntry
import FlowTemporalInvalidCompare
import Test262TemporalMonth

/-!
The fresh property bag is processed in field order for either choice of
calendar era keys. The for-of entries case sends a decimal string for the
year, whereas the other two forms send Number. The options object is not
passed to the factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}


open TemporalTypes (Part)

def fields (p : TemporalMonth.Program) (i y m : Nat) (era : Bool) : Code S Unit :=
  seq (TemporalFields.unbranded i) <|
    seq (checkAt 2 i Part.calendar.key (str p.calendar.name)) <|
      seq (TemporalFields.proceed i (bag p y m) (prefixFields p era)) <|
        checkAt 2 i Part.year.key (yearAtom p y).value

theorem fields_run (prepared : Prepared w i p y m) (era : Bool) :
    Trace (fields p i y m era) w () w := by
  refine trace_iff.mpr (seq_iff.mpr ⟨w,TemporalFields.unbranded_iff.mpr
    ⟨prepared.unbranded,rfl⟩,seq_iff.mpr ⟨w,checkAt_iff.mpr ⟨prepared.calendar,rfl⟩,
      seq_iff.mpr ⟨w,TemporalFields.proceed_iff.mpr ⟨(prepared.fields era).2,rfl⟩,
        checkAt_iff.mpr ⟨prepared.year,rfl⟩⟩⟩⟩)

def build (strict : Bool) (r : TemporalMonth.Realm) (p : TemporalMonth.Program)
    (y m : Nat) (era : Bool) : Code S ObjectId :=
  seq (path strict {} r.root r.fn p.target) <|
    (TemporalFields.build r.base (bag p y m)).bind fun j =>
      seq (fields p j y m era) (TemporalFields.create r.prototype (p.atMonth y m))

theorem build_run (made : Construct strict r p y m n w i t) (era : Bool) :
    Trace (build strict r p y m era) w i t := by
  obtain ⟨j,u,alloc,prepared,hit,created⟩ := made.allocation
  exact trace_iff.mpr (seq_iff.mpr ⟨w,path_iff.mpr ⟨made.lookup,rfl⟩,
    Flow.Runs.bind_iff.mpr ⟨j,u,TemporalFields.build_iff.mpr alloc,
      seq_iff.mpr ⟨u,trace_iff.mp (fields_run prepared era),
        TemporalFields.create_iff.mpr ⟨hit,created⟩⟩⟩⟩)

theorem build_unique (made : Construct strict r p y m n w i t)
    (run : Trace (build strict r p y m era) w j u) : j = i ∧ u = t :=
  TemporalWorld.unique run (build_run made era)

end JsProof.Test262.TemporalMonthComposition
