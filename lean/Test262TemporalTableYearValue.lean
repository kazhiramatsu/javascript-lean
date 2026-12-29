import Test262TemporalTableYearRealm

/-!
One iteration constructs a branded receiver and reads the day count.
Both table traversal and counted loops use the same inherited getter
rule, including the call receiver and the internal slot validation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open TemporalMonth (Realm)
open TemporalYear (CalendarRead value Same)
open GeneratorMeta (ascii)

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {y i : Nat}

def payload (p : Program) (y : Nat) := p.calendar.payload p.kind y

structure Construct (strict : Bool) (r : Realm) (p : Program) (y : Nat)
    (w : World S) (i : ObjectId) (t : World S) : Prop where
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.target
  allocation : ∃ j u, TemporalTypes.Made r.base w (bag p y) j u ∧ Prepared u j p y ∧
    World.create u r.prototype (payload p y) = some (i,t) ∧
    World.Created u r.prototype (payload p y) i t
  first : Series.Starts p.calendar p.kind y (payload p y)
  preserved : w.extendsHeap t

theorem construct (strict : Bool) (h : Live r p w) (small : y < Arrays.maxLength)
    (ok : p.calendar.valid p.kind y = true) : ∃ i t, Construct strict r p y w i t := by
  obtain ⟨j,u,alloc,obj,e⟩ := TemporalTypes.made r.base w (bag p y)
  have first := Series.starts ok
  obtain ⟨i,t,made,state⟩ := World.created u r.prototype first.valid
  exact ⟨i,t,h.lookup strict,⟨j,u,alloc,prepare obj (h.keep e).clean small,made,state⟩,first,
    World.append e state.2.2.2.2.2.2⟩

def Read (r : Realm) (p : Program) (t : World S) (i : Nat) (a : Answer) :=
  CalendarRead p.calendar p.kind .days r.getter t i a

theorem read {strict : Bool} (live : Live r p w) (made : Construct strict r p y w i t) :
    Read r p t i (Series.read p.calendar y .days) := by
  obtain ⟨j,u,_,_,_,state⟩ := made.allocation
  exact TemporalYear.inherited_read (field:=.days) made.first state (live.keep made.preserved).field

def label (p : Program) (name : Values.Text) : Option Values.Text :=
  if p.message then some (ascii "days in year " ++ name) else none

def Assertion (p : Program) (row : Row) (expected : Objects.Value)
    (name : Values.Text) (extra : Option Values.Text) :=
  Same (value (Series.read p.calendar row.year .days)) expected ∧
    (p.message = true → extra = some (ascii "days in year " ++ name)) ∧
    (p.message = false → extra = none)

theorem assertion (ok : Valid p) {a : Row} (mem : a ∈ p.rows) (name : Values.Text) :
    Assertion p a a.value name (label p name) := by
  rw [Assertion,(ok.each a mem).2.2]
  exact ⟨TemporalYear.same (.num a.days),fun h => by rw [label,h];rfl,fun h => by rw [label,h];rfl⟩

end JsProof.Test262.TemporalTable.Years
