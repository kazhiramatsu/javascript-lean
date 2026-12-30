import Test262TemporalMonthReferenceStep

/-!
Array iteration always observes the next original row. Both the
reference-period chain and the remaining array suffixed at the next
index are available after arbitrary earlier calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMonthBound (literal LiteralObject allocateError CaughtTrace)
open TemporalLunarPair (Present Stream ArrayLiteral arrayLiteral)

variable {l : Layout} {xs : List Period} {x : Row} {a b : Date} {z : Year}
variable {S : Type} {w t : World S} {r : Realm} {i j : ObjectId}
  {s : Civil.System} {c : Code} {fs : Enumerate.Fields}
variable {rs : List Row} {n : Nat}

inductive Visits (strict : Bool) (r : Realm) (xs : List Period) (l : Layout) (j : ObjectId) :
    World S → List Row → ObjectId → Nat → World S → Prop where
  | done {w : World S} {i n : Nat} :
    Stream w.heap j i n 0 → Visits strict r xs l j w [] i n w
  | next {w u t : World S} {x : Row} {rs : List Row} {i n : Nat} :
    TagOrder.Read w.heap j n (.object i) → Body strict r xs l x i w u →
    Visits strict r xs l j u rs (i+1) (n+1) t → Visits strict r xs l j w (x::rs) i n t

theorem visit {l : Layout} (strict : Bool) (live : Live r site w) (full : Complete l.system xs)
    (allow : allowed l)
    (table : Present (host r) w.heap rs i) (stream : Stream w.heap j i n rs.length)
    (ok : rs.all (checkRow xs l)) :
    ∃ t, Visits strict r xs l j w rs i n t ∧ w.extendsHeap t := by
  induction rs generalizing w i n with
  | nil => exact ⟨w,.done stream,World.unchanged w⟩
  | cons x rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases table with
    | more head rest =>
      obtain ⟨hit,more⟩ := Stream.next stream
      obtain ⟨u,step,kept⟩ := runBody strict live full allow head ok.1
      have holds : TemporalLunarDelta.Preserves w.heap u.heap :=
        fun j o node => (kept.2 j o node).1
      obtain ⟨t,tail,pres⟩ := ih (live.preserved kept) (rest.keep holds) (more.keep holds) ok.2
      exact ⟨t,.next hit step tail,World.append kept pres⟩

end JsProof.Test262.TemporalMonthReference
