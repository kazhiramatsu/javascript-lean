import Test262TemporalRelationsInvoke

/-!
Discharge each assertion using the computed relation. The three
possible signs are represented exactly as Numbers. Each Boolean is
true exactly for equality of all participating internal slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

inductive Passed (a b : Stamp) (k : Int) : Mode → Expected → Prop
  | sign : (Literal.integer k).Exact → Passed a b k .compare (.sign k)
  | truth {v : Bool} : same a b k = v → (v = true ↔ Relations.matchesSlots a b) →
      Passed a b k .equal (.flag v)

theorem passed {k : Int} {mode : Mode} {answer : Expected} (result : Relations.Result a b k)
    (ok : answer.accepts a b k mode = true) : Passed a b k mode answer := by
  cases mode <;> cases answer <;> simp only [Expected.accepts] at ok
  · have eq := of_decide_eq_true ok
    subst_vars
    apply Passed.sign
    apply Literal.exact_value
    rcases result.rule.range with rfl | rfl | rfl <;> decide
  · cases ok
  · cases ok
  · have eq := of_decide_eq_true ok
    exact .truth eq (eq ▸ result.equals)

def Ran (strict : Bool) (r : Realm) (s : Signature) (e : Env) (q : Query)
    (m n : Memory S) :=
  ∃ a b i j k, Pair strict r s e m q a b i j n ∧ Relations.Result a b k ∧
    Passed a b k s.mode q.expect

theorem run (strict : Bool) (live : Home r s m.state) (allowed : s.family ≠ .duration)
    (env : Present r s.family writable ds e m) (ok : q.valid s ds = true) :
    ∃ n, Ran strict r s e q m n ∧ Ext m n := by
  rw [Query.valid,Bool.and_eq_true] at ok
  obtain ⟨a,read,tail⟩ := TemporalTransfer.some_hit ok.2
  obtain ⟨b,other,more⟩ := TemporalTransfer.some_hit tail
  obtain ⟨k,hit,agrees⟩ := TemporalTransfer.some_hit more
  obtain ⟨i,j,n,pair,ext⟩ := invoke strict live env read other ok.1
  have left := pair.left.value.brand
  have right := pair.right.value.brand
  have result := Relations.result (a := a) (b := b) (left.trans right.symm)
    (fun bad => allowed (left.symm.trans bad)) hit
  exact ⟨n,⟨a,b,i,j,k,pair,result,passed result agrees⟩,ext⟩

end JsProof.Test262.TemporalRelations
