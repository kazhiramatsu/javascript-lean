import Test262TemporalBinaryDurationLoop

/-!
A second table is allocated only after the entire failing loop. Its receiver is the original zero duration, with all effects of prior iterations retained.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {v x : V} {row : Row} {ys : List Row} {m : Method} {strict : Bool}

structure Program where
  method : Method
  first : List Row
  second : List Row := []
  deriving Lean.ToExpr

def validTable (m : Method) (rows : List Row) : Bool :=
  decide (0 < rows.length ∧ rows.length ≤ Arrays.maxLength) && rows.all (accepts m)

def check (p : Program) : Bool :=
  validTable p.method p.first &&
    match p.method with
    | .arithmetic _ => validTable p.method p.second
    | _ => p.second.isEmpty

def Table (strict : Bool) (r : Realm) (fn i : ObjectId) (m : Method) (w : World S)
    (rows : List Row) (t : World S) :=
  0 < rows.length ∧ ∃ vs u a b, Pairs r fn w rows vs u ∧ TemporalTypes.Literal r u vs a b ∧
    Loop strict r m i a vs.length b 0 rows vs t

def After (strict : Bool) (r : Realm) (fn i : ObjectId) (p : Program) (u t : World S) :=
  match p.method with
  | .arithmetic _ => Table strict r fn i p.method u p.second t
  | _ => p.second = [] ∧ t = u

def Executed (strict : Bool) (p : Program) (r : Realm) (fn : ObjectId) (w t : World S) :=
  ∃ i b u, Setup r w p.method i b ∧ Table strict r fn i p.method b p.first u ∧
    After strict r fn i p u t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S} (r : Realm) (fn : ObjectId) (w : World S), Global r fn p.method w →
    ∃ t, Executed strict p r fn w t ∧ w.extendsHeap t

variable {p : Program} {rows : List Row}

theorem table (strict : Bool) (h : Active r fn i m w) (ok : validTable m rows = true) :
    ∃ t, Table strict r fn i m w rows t ∧ w.extendsHeap t := by
  rw [validTable,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨someRows,small⟩,all⟩ := ok
  obtain ⟨vs,u,made,size,wu,loaded⟩ := pairs r fn w rows
  have bound : vs.length ≤ Arrays.maxLength := size.symm ▸ small
  obtain ⟨a,b,lit,items,ub⟩ := TemporalTypes.literal r u bound
  obtain ⟨t,run,bt⟩ := loop strict ((h.more wu).more ub) items (loaded _ ub) all
  exact ⟨t,⟨someRows,vs,u,a,b,made,lit,run⟩,World.append wu (World.append ub bt)⟩

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w start
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨first,second⟩ := ok
  obtain ⟨i,b,init,h,wb⟩ := setup start
  obtain ⟨u,one,bu⟩ := table strict h first
  have after : ∃ t, After strict r fn i p u t ∧ u.extendsHeap t := by
    unfold After
    cases eq : p.method <;> rw [eq] at second
    case arithmetic sub =>
      have hit := h.more bu
      rw [eq] at hit
      exact table strict hit second
    all_goals exact ⟨_,⟨List.isEmpty_iff.mp second,rfl⟩,World.unchanged _⟩
  obtain ⟨t,two,ut⟩ := after
  exact ⟨t,⟨i,b,u,init,one,two⟩,World.append wb (World.append bu ut)⟩

theorem realized (h : Verified strict p) :
    ∃ r fn, ∃ w t : World Unit, Global r fn p.method w ∧ Executed strict p r fn w t := by
  have start := Example.initial p.method
  obtain ⟨_,run,_⟩ := h _ _ _ start
  exact ⟨_,_,_,_,start,run⟩

end JsProof.Test262.TemporalBinaryDuration
