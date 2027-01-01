import FlowTemporalAccessorDeclare

/-!
Inline accesses need no lexical cell. A named receiver is read back from
its own initialized binding before each access. Pending and freshness
follow from the whole list of declarations on a fresh Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open Flow.Counter
variable {ks : List Key} {name : Option String}

theorem determined {A B : Type} {op : Code A B} {a b c : A} {val : B}
    (left : Trace op a val b) (right : Trace op a val c) : b = c := by
  rw [trace_iff] at left right
  induction left generalizing c with
  | done => cases right; rfl
  | read _ ih => cases right with | read h => exact ih h
  | write _ ih => cases right with | write h => exact ih h
  | request => contradiction

theorem reserved (distinct : ks.Nodup)
    (run : Trace (declareAll strict ks) ⟨global,[]⟩ () e) :
    e.target = global ∧ Pending e ks := by
  obtain ⟨_,decl,target,pending,_⟩ := TopLevel.Constants.prepare
    (e := ⟨global,[]⟩) strict distinct (fun _ _ => rfl)
  have other := declared_iff.mpr decl
  have same := determined other run
  cases same
  exact ⟨target,pending⟩

def assign (strict : Bool) (i : ObjectId) : Option String → Code Env Unit
  | none => .done ()
  | some x => setConst strict (key x) (.object i)

theorem bind_iff :
    Trace (assign strict i name) e () f ↔ TemporalAccessor.Bind strict i name e f := by
  cases name with
  | none =>
    exact ⟨fun run => (by cases trace_iff.mp run; exact .inline),
      fun bound => by cases bound; exact trace_iff.mpr .done⟩
  | some x =>
    rw [assign,initialized_iff]
    exact ⟨.bound,fun bound => by cases bound; assumption⟩

theorem retained (bound : TemporalAccessor.Bind strict i name e f) :
    f.target = e.target := by
  cases bound with
  | inline => rfl
  | bound h => exact h.global

def receiver (strict : Bool) (i : ObjectId) : Option String → Code Env Unit
  | none => .done ()
  | some x => see strict (key x) (.object i)

theorem receiver_ok (bound : TemporalAccessor.Bind strict i name e f) :
    Trace (receiver strict i name) f () f := by
  cases bound with
  | inline => exact trace_iff.mpr .done
  | bound h => exact see_iff.mpr ⟨h.result,rfl⟩

theorem receiver_iff (bound : TemporalAccessor.Bind strict i name e f) :
    Trace (receiver strict i name) f () g ↔ f = g := by
  have h := receiver_ok bound
  exact ⟨fun run => determined h run,
    fun eq => by cases eq; exact h⟩

def repeatedRead (strict : Bool) (a : Row) (i : ObjectId) : Code Env Unit :=
  if a.typeTest.isSome then receiver strict i a.binding else .done ()

theorem repeated_iff (bound : TemporalAccessor.Bind strict i a.binding e f) :
    Trace (repeatedRead strict a i) f () g ↔ f = g := by
  unfold repeatedRead
  split
  · exact receiver_iff bound
  · rw [trace_iff,Flow.Runs.done_iff,and_iff_right rfl]

end JsProof.Test262.TemporalAccessorComposition
