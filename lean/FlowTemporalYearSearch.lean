import FlowTemporalYearGetter

/-!
Retrieve the inherited includes method on the retained table and invoke
the full indexed search on that same receiver. The successful result
contains the actual post-search heap.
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

open ArrayCallback (indexValue)
open ArrayCallback.Dense (base)
open ArraySearch.Dense (request)

variable {xs : List Nat} {hit : Bool} {call : Calls S}

def includes (call : Calls S) (i n y : Nat) : Code S Bool :=
  .action (fun w => do
    let (.normal (.primitive (.flag b)),h) ←
      ArraySearch.invoke (base call) w.heap (request i (indexValue y)) n | none
    return (b,{w with heap := h})) "expected Boolean from Array.prototype.includes"

theorem includes_iff : Runs sys (includes call i n y) w hit w ↔
    ArraySearch.invoke (base call) w.heap (request i (indexValue y)) n =
      some (.normal (.primitive (.flag hit)),w.heap) := by
  rw [includes,Runs.action_iff]
  constructor
  · intro ok
    cases found : ArraySearch.invoke (base call) w.heap (request i (indexValue y)) n with
    | none => rw [found] at ok; cases ok
    | some pair =>
      rw [found] at ok
      obtain ⟨out,h⟩ := pair
      cases out with
      | typeError | throwValue => cases ok
      | normal v =>
        cases v with
        | object | symbol => cases ok
        | primitive d =>
          cases d <;> try cases ok
          rename_i b
          change some (b,{w with heap := h}) = some (hit,w) at ok
          have eq := Option.some.inj ok
          have first : b = hit := congrArg Prod.fst eq
          have post : h = w.heap := congrArg (fun x => x.2.heap) eq
          rw [first,post]
  · intro ok; rw [ok]; rfl

def search (r : TemporalYear.Realm) (call : Calls S) (ref : Option ObjectId)
    (xs : List Nat) (y : Nat) : Code S Bool :=
  match ref with
  | none => .blocked "missing year table"
  | some id =>
    seq (checkAt 2 id (key "includes") (.object r.includes)) (includes call id xs.length y)

theorem search_iff :
    (∀ call, Trace (search r call ref xs y) w hit w) ↔ TemporalYear.Search r w ref xs y hit := by
  constructor
  · intro all
    cases ref with
    | none => cases trace_iff.mp (all refuse)
    | some id =>
      refine ⟨id,rfl,fun call => ?_⟩
      obtain ⟨_,pre,seen⟩ := seq_iff.mp (trace_iff.mp (all call))
      obtain ⟨found,eq⟩ := checkAt_iff.mp pre
      cases eq
      exact ⟨found call,includes_iff.mp seen⟩
  · rintro ⟨id,rfl,each⟩ call
    exact trace_iff.mpr (seq_iff.mpr ⟨_,checkAt_iff.mpr ⟨fun f => (each f).1,rfl⟩,
      includes_iff.mpr (each call).2⟩)

theorem missing_table (call : Calls S) :
    ¬ Trace (search r call none xs y) w hit t := fun run => by cases trace_iff.mp run

end JsProof.Test262.TemporalYearComposition
