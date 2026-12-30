import Test262TemporalMonthReferenceVisits

/-!
Allocate the entire table, execute the optional pre-loop probes and
then visit every row. The universal result includes a concrete realm
as a witness for the assumptions on PlainMonthDay.from.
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
variable {q : Program}

def Executed (strict : Bool) (r : Realm) (q : Program) (w t : World S) :=
  ∃ xs u j v, Complete q.layout.system xs ∧ ArrayLiteral (host r) q.rows w u j ∧
    Bad strict r q.layout.system u q.layout.intro v ∧
    Visits strict r xs q.layout j v q.rows w.heap.nodes.length 0 t ∧ w.extendsHeap t

def Verified (strict : Bool) (q : Program) :=
  allowed q.layout = true ∧ q.rows.isEmpty = false ∧
    ∀ (S : Type) (r : Realm) (w : World S),
      Live r site w → ∃ t, Executed strict r q w t

theorem verified (ok : check q) (strict : Bool) : Verified strict q := by
  unfold check at ok
  cases data : periods q.layout.system with
  | none => rw [data] at ok; cases ok
  | some xs =>
    rw [data] at ok
    change checkWith xs q = true at ok
    rw [checkWith,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_true_eq] at ok
    have full := complete data
    have valid := ok.1.1.1
    refine ⟨valid,ok.1.1.2,?_⟩
    intro S r w live
    obtain ⟨u,j,table⟩ := arrayLiteral (host r) w (xs:=q.rows) ok.1.2
    have here := live.preserved table.kept
    obtain ⟨v,before,e⟩ := badCalls strict here (badCases valid).1
    have keeps : TemporalLunarDelta.Preserves u.heap v.heap :=
      fun i o node => (e.2 _ _ node).1
    obtain ⟨t,calls,f⟩ := visit strict (here.preserved e) full valid
      (table.inner.keep keeps) (table.stream.keep keeps) ok.2
    exact ⟨t,xs,u,j,v,full,table,before,calls,World.append table.kept (World.append e f)⟩

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r, ∃ w t : World Unit, Live r site w ∧ Executed strict r q w t := by
  have initial := TemporalInvalid.Example.live site
  obtain ⟨t,trace⟩ := ok.2.2 _ _ _ initial
  exact ⟨_,_,t,initial,trace⟩

end JsProof.Test262.TemporalMonthReference
