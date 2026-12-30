import Test262TemporalRelativeRoundCall

/-!
The outer array and both nested defaulted lists are built in the same
heap. Validate constructors, mode spelling and all expected rows.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)
variable {S : Type} {w t v z : World S} {r : Realm} {i j id l fn g : ObjectId}
  {d e : Duration} {a b : Date} {m : Mode} {unit : Text} {xs : List Literal} {strict : Bool}
open TemporalPrecision (Pristine Bag)
open TemporalInvalid.Example (box)
open TemporalDelta (triple write seen)

theorem entries (r : Realm) {xs : List Row} (ok : xs.all (both m a b d) = true) :
    TemporalRound.Prepare (S := S) (write r) seen xs := by
  intro x mem w
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp ok x mem)
  obtain ⟨y,v,built,wv,showY⟩ := TemporalRound.value r w (small left)
  obtain ⟨t,u,other,vu,showT⟩ := TemporalRound.value r v (small right)
  have three : (triple x y t).length ≤ Arrays.maxLength := by change 3 ≤ _; decide
  obtain ⟨k,z,init,items,uz⟩ := TemporalTypes.literal r u three
  have wz := World.append wv (World.append vu uz)
  refine ⟨_,_,⟨y,v,t,u,k,built,other,init,rfl⟩,wz,?_⟩
  intro final after
  have next := World.append uz after
  exact ⟨k,y,t,rfl,items.later after,showY _ (World.append vu next),showT _ next⟩


structure Program where
  source : Input
  left : Input
  right : Input
  rows : List Row
  spelling : Text
  deriving Repr, Lean.ToExpr

def input (p : Program) : Option (Duration × Date × Date × Mode) := do
  let ⟨.duration d,0⟩ ← TemporalRound.prepare p.source | none
  let ⟨.date a,0⟩ ← TemporalRound.prepare p.left | none
  let ⟨.date b,0⟩ ← TemporalRound.prepare p.right | none
  let mode ← Rounding.readMode p.spelling
  guard (p.spelling = ascii mode.name)
  guard (negateDuration d).valid
  return (d,a,b,mode)

def check (p : Program) :=
  site.target.admitted && !p.rows.isEmpty && decide (p.rows.length ≤ Arrays.maxLength) &&
    (input p).any (fun (d,a,b,m) => p.rows.all (both m a b d))

structure Checked (p : Program) (d : Duration) (a b : Date) (m : Mode) : Prop where
  listed : site.target.Listed
  nonempty : p.rows.isEmpty = false
  small : p.rows.length ≤ Arrays.maxLength
  base : TemporalRound.Converted p.source (duration d)
  left : TemporalRound.Converted p.left (date a)
  right : TemporalRound.Converted p.right (date b)
  mode : Rounding.readMode p.spelling = some m
  spelling : p.spelling = ascii m.name
  neg : (negateDuration d).valid = true
  tests : p.rows.all (both m a b d) = true

theorem checked {p : Program} (ok : check p = true) :
    ∃ d a b m, Checked p d a b m := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨listed,nonempty⟩,size⟩,more⟩ := ok
  cases init : input p <;> rw [init] at more
  · cases more
  obtain ⟨⟨v,off⟩,base,init⟩ := Exact.next init
  cases v <;> try cases init
  cases off <;> try cases init
  rename_i n
  cases n <;> try cases init
  obtain ⟨⟨v,off⟩,left,init⟩ := Exact.next init
  cases v <;> try cases init
  cases off <;> try cases init
  rename_i n
  cases n <;> try cases init
  obtain ⟨⟨v,off⟩,right,init⟩ := Exact.next init
  cases v <;> try cases init
  cases off <;> try cases init
  rename_i n
  cases n <;> try cases init
  obtain ⟨mode,read,init⟩ := Exact.next init
  obtain ⟨_,name,init⟩ := Exact.next init
  obtain ⟨_,valid,init⟩ := Exact.next init
  cases init
  unfold guard at name
  split at name <;> try cases name
  exact ⟨_,_,_,_,TemporalBuiltin.listed listed,nonempty,size,TemporalRound.converted base,
    TemporalRound.converted left,TemporalRound.converted right,read,by assumption,guarded valid,more⟩

end JsProof.Test262.TemporalRelativeRound
