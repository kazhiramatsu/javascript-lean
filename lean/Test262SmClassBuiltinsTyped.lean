import Test262SmClassBuiltinsCalls

/-!
The for-of body runs all four construction cases at the current element before the following next call. The fresh iterator results preserve the original typed constructor table. Body allocations live in separate projections and leave the iterated array untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassBuiltins
open Objects
open GeneratorMeta (ascii V key flag num str)
open TypedArrays (Element)

open GeneratorMeta (fn link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmSuperDispatch (Form Plan Invoked forwards)

open IteratorResult (doneKey valueKey)

abbrev World := Indexed.World Unit
def iterator := Indexed.plain SmSuperSpread.layout (S:=Unit)

structure Active (w : World) : Prop where
  kind : w.cursor.kind = .value
  intact : ∀ i o, population.node i = some o → w.heap.node i = some o

theorem preserved {w out} (ok : Active w) (step : Indexed.Step iterator w out) :
    Active out.2 := by
  cases step with
  | completed => exact ⟨ok.kind,fun i o eq => Heap.allocate_preserves (ok.intact i o eq) _⟩
  | exhausted _ measured _ _ =>
    cases (Indexed.plain_length measured).1
    exact ⟨ok.kind,fun i o eq => Heap.allocate_preserves (ok.intact i o eq) _⟩
  | emit _ measured _ _ picked =>
    cases (Indexed.plain_length measured).1
    rw [ok.kind] at picked
    cases picked with
    | value element =>
      cases (Indexed.plain_element element deny).1
      exact ⟨ok.kind,fun i o eq => Heap.allocate_preserves (ok.intact i o eq) _⟩

inductive Roster : List Element → List V → Prop
  | nil : Roster [] []
  | cons : population.node i = some (typedObject e) → Roster es vs →
    Roster (e::es) (.object i::vs)

theorem roster_exact : Roster Columns columns :=
  .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl
    (.cons rfl (.cons rfl .nil))))))))

def Series (p : Program) (jobs : List Job) := ∀ j ∈ jobs, Ran p j

inductive Visits (p : Program) : World → List Element → World → Prop where
  | stop : Indexed.Step iterator w (j,t) →
    Indexed.read t.heap j doneKey = some (flag true) → Visits p w [] t
  | more : Indexed.Step iterator w (j,t) →
    Indexed.read t.heap j doneKey = some (flag false) →
    Indexed.read t.heap j valueKey = some (.object i) →
    t.heap.node i = some (typedObject e) → Series p (column e) →
    Visits p t es z → Visits p w (e::es) z

theorem one_column {p} (ok : eligible p = true) (e : Element) : Series p (column e) := by
  intro j mem
  simp only [column,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ran_iff.mpr ⟨ok,rfl⟩

theorem interleaved {p es xs w t} (ok : eligible p = true) (roster : Roster es xs)
    (ready : Active w) (steps : Indexed.Collected iterator w xs t) :
    Visits p w es t := by
  induction roster generalizing w with
  | nil =>
    cases steps with
    | stop step done => exact .stop step done
  | cons found _ ih =>
    cases steps with
    | more step live value rest =>
      have active := preserved ready step
      exact .more step live value (active.intact _ _ found) (one_column ok _) (ih active rest)

def Typed (p : Program) :=
  SmSuperSpread.Allocated population columns 18 (page columns) ∧
  ∃ t, SmSuperSpread.Spread (page columns) 18 columns.length columns t ∧
    Visits p (SmSuperSpread.start (page columns) 18) Columns t ∧
      t.heap.node 18 = some (row columns) ∧ t.cursor.source = none

theorem visited {p} (ok : eligible p = true) : Typed p := by
  obtain ⟨allocated,_,drain,kept,stop⟩ := expands (xs:=columns) (by decide)
  have active : Active (SmSuperSpread.start (page columns) 18) :=
    ⟨rfl,fun i o old => Heap.allocate_preserves (allocated.keep i o old) _⟩
  exact ⟨allocated,_,drain,interleaved ok roster_exact active drain.steps,kept,stop⟩

end JsProof.Test262.SmClassBuiltins
