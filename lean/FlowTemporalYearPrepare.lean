import FlowTemporalFieldsBag
import FlowTemporalPath
import FlowCounterProgram
import Test262TemporalYear

/-!
A successful from call reads the namespace and method, builds its bag,
reads the calendar, converts the ordered fields, and creates the result.
The two permitted choices of CalendarExtraFields share one final state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def prepare (p : TemporalYear.Program) (i y : Nat) (era : Bool) : Code S Unit :=
  seq (TemporalFields.unbranded i)
    (seq (checkAt 2 i TemporalTypes.Part.calendar.key (str p.calendar.name))
      (TemporalFields.proceed i (bag p y) (keys p.kind era)))

theorem prepare_iff : Runs sys (prepare p i y era) w () t ↔
    w.internal i = none ∧
    TemporalTypes.Seen w i .calendar (some (.text (ascii p.calendar.name))) ∧
    TemporalTypes.Access w i (bag p y) (keys p.kind era) .proceed ∧ w = t := by
  rw [prepare,seq_iff]
  constructor
  · rintro ⟨_,test,tail⟩
    obtain ⟨absent,rfl⟩ := TemporalFields.unbranded_iff.mp test
    obtain ⟨_,cal,get⟩ := seq_iff.mp tail
    obtain ⟨seen,rfl⟩ := checkAt_iff.mp cal
    exact ⟨absent,seen,TemporalFields.proceed_iff.mp get⟩
  · rintro ⟨absent,seen,access,eq⟩
    exact ⟨_,TemporalFields.unbranded_iff.mpr ⟨absent,rfl⟩,seq_iff.mpr
      ⟨_,checkAt_iff.mpr ⟨seen,rfl⟩,TemporalFields.proceed_iff.mpr ⟨access,eq⟩⟩⟩

theorem prepared_iff : (∀ era, Trace (prepare p i y era) w () w) ↔ Prepared w i p y := by
  constructor
  · intro h
    obtain ⟨none,cal,seen,_⟩ := prepare_iff.mp (trace_iff.mp (h false))
    have year : TemporalTypes.Part.year ∈ keys p.kind false := by cases p.kind <;> decide
    have month : TemporalTypes.Part.month ∈ keys p.kind false := by cases p.kind <;> decide
    have a := TemporalFields.visited seen year
    have b := TemporalFields.visited seen month
    rw [(numbers p y).1] at a
    rw [(numbers p y).2] at b
    exact ⟨none,cal,fun era => (prepare_iff.mp (trace_iff.mp (h era))).2.2.1,a,b⟩
  · exact fun h era => trace_iff.mpr (prepare_iff.mpr
      ⟨h.unbranded,h.calendar,h.fields era,rfl⟩)

def factory (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (y : Nat) (era : Bool) : Code S ObjectId :=
  seq (path strict {} r.root r.fn p.target) <|
    (TemporalFields.build r.base (bag p y)).bind fun j =>
      seq (prepare p j y era) (TemporalFields.create r.prototype (PayloadAt p y))

theorem factory_iff : Trace (factory strict r p y era) w i t ↔
    TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target ∧
      ∃ j u, TemporalTypes.Made r.base w (bag p y) j u ∧ Trace (prepare p j y era) u () u ∧
        World.create u r.prototype (PayloadAt p y) = some (i,t) ∧
        World.Created u r.prototype (PayloadAt p y) i t := by
  rw [trace_iff,factory,seq_iff]
  constructor
  · rintro ⟨_,name,rest⟩
    obtain ⟨found,rfl⟩ := path_iff.mp name
    obtain ⟨j,u,alloc,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,read,created⟩ := seq_iff.mp more
    cases (prepare_iff.mp read).2.2.2
    exact ⟨found,j,u,TemporalFields.build_iff.mp alloc,trace_iff.mpr read,
      TemporalFields.create_iff.mp created⟩
  · rintro ⟨found,j,u,alloc,got,created⟩
    exact ⟨_,path_iff.mpr ⟨found,rfl⟩,Runs.bind_iff.mpr
      ⟨j,u,TemporalFields.build_iff.mpr alloc,seq_iff.mpr
        ⟨u,trace_iff.mp got,TemporalFields.create_iff.mpr created⟩⟩⟩

theorem creation_iff : Construct strict r p y w i t ↔
    Series.Starts p.calendar p.kind y (PayloadAt p y) ∧
    ∀ era, Trace (factory strict r p y era) w i t := by
  constructor
  · intro creation
    obtain ⟨j,u,alloc,obj,made⟩ := creation.allocation
    exact ⟨creation.first,fun era => factory_iff.mpr
      ⟨creation.lookup,j,u,alloc,prepared_iff.mpr obj era,made⟩⟩
  · rintro ⟨first,all⟩
    obtain ⟨found,j,u,alloc,_,made,state⟩ := factory_iff.mp (all false)
    have ok : Prepared u j p y := by
      apply prepared_iff.mp
      intro era
      obtain ⟨_,j',u',alloc',ran,_⟩ := factory_iff.mp (all era)
      cases alloc'.2.1.trans alloc.2.1.symm
      cases alloc'.2.2.trans alloc.2.2.symm
      exact ran
    exact ⟨found,⟨_,_,alloc,ok,made,state⟩,first,
      World.append (TemporalFields.retained alloc).1 state.2.2.2.2.2.2⟩

end JsProof.Test262.TemporalYearComposition
