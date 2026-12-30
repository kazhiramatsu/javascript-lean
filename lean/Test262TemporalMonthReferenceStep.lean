import Test262TemporalMonthReferenceWorld

/-!
Read the destructured record before either construction. Every
exception extends the same world used by the following request. The
last object carries the reference date of the constrained month.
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

structure Body (strict : Bool) (r : Realm) (xs : List Period) (l : Layout)
    (x : Row) (i : ObjectId) (w t : World S) : Prop where
  fields : allRead w.heap i x.fields
  results : ∃ a b u v z j, Results xs l x a b ∧
    Matched strict r l.system x w a u ∧ Bad strict r l.system u l.inside v ∧
    CaughtTrace strict r v (outside l.system x l.excess.reject) .reject z ∧
    From strict r (outside l.system x l.excess.constrain) z b j t ∧ Instance r t j b

theorem runBody (strict : Bool) (live : Live r site w) (full : Complete l.system xs)
    (allow : allowed l) (node : w.heap.node i = some (TemporalLunarDelta.bag (host r) x.fields))
    (ok : checkRow xs l x) : ∃ t, Body strict r xs l x i w t ∧ w.extendsHeap t := by
  obtain ⟨a,b,h⟩ := derived full ok
  obtain ⟨u,both,e⟩ := matchPair strict live l.system x h.both.stored h.arguments
  obtain ⟨v,invalid,f⟩ := badCalls strict (live.preserved e) (badCases allow).2
  have live' := (live.preserved e).preserved f
  obtain ⟨z,threw,g⟩ := allocateError strict live' .reject h.reject
  obtain ⟨j,t,call,last,kept⟩ := make strict (live'.preserved g) h.constrain h.adjusted.stored
  have fields := TemporalLunarDelta.readAll (r:=host r) node h.data
  exact ⟨t,⟨fields,a,b,u,v,z,j,h,both,invalid,threw,call,last⟩,
    World.append (World.append e f) (World.append g kept)⟩

end JsProof.Test262.TemporalMonthReference
