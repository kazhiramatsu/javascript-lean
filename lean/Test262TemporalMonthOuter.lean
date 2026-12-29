import Test262TemporalMonthHead

/-!
Track both outer iterations, including the final active Array iterator
and the result object for its third, exhausted, step.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open TopLevel (Env)
open ArrayCallback (indexValue)
open Iteration
variable {S : Type} {w t : World S} {r : Realm} {p : Program}
  {env out : Env} {strict : Bool} {row : Row} {x : Objects.Value}

structure Turn (strict : Bool) (p : Program) (r : Realm) (row : Row) (x : Objects.Value)
    (env : Env) (w : World S) (out : Env) (t : World S) : Prop where
  run : ∃ id u active after,
    Unpack r p row w x id u ∧ Active strict p row id env active ∧
    Inner strict r p row id active u after t ∧ out = leave env after
  fields : Vars p out
  locals : out.locals = env.locals
  finalMonth : out.read (.script strict) month = some (indexValue (p.stop row))
  lexical : p.source = .computed → out.target.own year = env.target.own year
  assigned : p.source ≠ .computed → out.read (.script strict) year =
    some (yearAtom p row.year).value
  array : p.source = .entries → ∃ i, out.read (.script strict) days = some (.object i) ∧
    TemporalYear.Table t r.arrayProto i row.cells
  kept : w.extendsHeap t

theorem array_bound {id} (arr : Bound r p row w id) (src : p.source = .entries) :
    ∃ j, id = some j ∧ TemporalYear.Table w r.arrayProto j row.cells := by
  cases arr with
  | entry _ h => exact ⟨_,rfl,h⟩
  | computed no _ _ _ | choice no => rw [src] at no; contradiction

theorem turn (strict : Bool) (live : Live r p w) (h : Vars p env)
    (ok : Bounds p) (fit : p.range row) (every : All p row) (arg : Argument r p row w x) :
    ∃ out t, Turn strict p r row x env w out t := by
  obtain ⟨id,u,unpacked,bound,pre⟩ := unpack live arg
  obtain ⟨active,entered⟩ := head strict h bound
  obtain ⟨_,old,initialized⟩ := entered.2.2.1
  obtain ⟨after,t,loop⟩ := inner strict (live.keep pre) ok fit every bound
    (env:=active) entered.2.2.1.1 initialized
  obtain ⟨vars,counter,lexical,numeric,cells⟩ := entered.2.2.2 after loop.2.2.1
  refine ⟨leave env after,t,⟨_,_,_,_,unpacked,entered,loop,rfl⟩,vars,rfl,counter,
    lexical,numeric,?_,World.append pre loop.2.2.2.2⟩
  intro src
  obtain ⟨j,eq,arr⟩ := array_bound loop.2.2.2.1.1 src
  exact ⟨j,cells src j eq,arr⟩

def Exhausted (r : Realm) (i : Nat) (w t : World S) :=
  let j := w.heap.nodes.length
  Indexed.Step (Indexed.plain (position r)) (running w i 2) (j,Indexed.stopped (running t i 2)) ∧
    Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag true)) ∧ w.extendsHeap t

-- The second pull starts in the heap left by the first complete row.
-- Normal exhaustion does not call return on the outer iterator.
def Outer (strict : Bool) (p : Program) (r : Realm) (env : Env) (w : World S)
    (out : Env) (t : World S) :=
  ∃ i x y u j a b mid c d e,
    Ready r p w i x y u ∧ Opened r u i j a ∧ Request r i 0 a x b ∧
    Turn strict p r p.a x env b mid c ∧ Request r i 1 c y d ∧
    Turn strict p r p.b y mid d out e ∧ Exhausted r i e t

structure EndState (strict : Bool) (p : Program) (r : Realm) (env : Env) (w : World S)
    (out : Env) (t : World S) : Prop where
  vars : Vars p out
  locals : out.locals = env.locals
  monthValue : out.read (.script strict) month = some (indexValue (p.stop p.b))
  lexical : p.source = .computed → out.target.own year = env.target.own year
  assigned : p.source ≠ .computed → out.read (.script strict) year =
    some (yearAtom p p.b.year).value
  daysArray : p.source = .entries → ∃ i, out.read (.script strict) days = some (.object i) ∧
    TemporalYear.Table t r.arrayProto i p.b.cells
  kept : w.extendsHeap t

theorem outer (strict : Bool) (live : Live r p w) (h : Vars p env) (ok : Bounds p)
    (left : All p p.a) (right : All p p.b) :
    ∃ out t, Outer strict p r env w out t ∧ EndState strict p r env w out t := by
  obtain ⟨i,x,y,u,start⟩ := ready live ok
  have op := opened (live.tools.keep start.kept) start.iterable
  have before := u.push_preserves (iter r) none
  have a := pull (start.iterable.keep before) (by decide : 0 < 2) (v:=x) rfl
  have e := World.append before a.2.2.2
  obtain ⟨mid,c,first⟩ := turn strict (live.keep (World.append start.kept e))
    h ok ok.2.2.1 left (start.left.keep e)
  have toMid := World.append e first.kept
  have b := pull (start.iterable.keep toMid) (by decide : 1 < 2) (v:=y) rfl
  have g := World.append toMid b.2.2.2
  obtain ⟨out,z,second⟩ := turn strict (live.keep (World.append start.kept g))
    first.fields ok ok.2.2.2 right (start.right.keep g)
  have toEnd := World.append g second.kept
  have finalStep := end_step (start.iterable.keep toEnd)
  refine ⟨out,pushResult r z .undef true,⟨_,_,_,_,_,_,_,_,_,_,_,start,op,a,first,b,
    second,finalStep⟩,second.fields,second.locals.trans first.locals,second.finalMonth,
    fun src => (second.lexical src).trans (first.lexical src),second.assigned,?_,
    World.append start.kept (World.append toEnd finalStep.2.2)⟩
  intro src
  obtain ⟨j,n,arr⟩ := second.array src
  exact ⟨j,n,(finalStep.2.2.2 _ _ arr).1⟩

end JsProof.Test262.TemporalMonth
