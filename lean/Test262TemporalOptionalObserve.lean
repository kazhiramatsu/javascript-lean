import Test262TemporalOptionalRealm

/-!
Two object-valued results are distinct, with their original payloads still
readable in the final heap. Equality uses the inherited method on the first
result. The duration helper checks ten exactly representable components.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

open TemporalText (Returned)
open TemporalHelpers (Matches)

def agrees (a : Assertion) : ISO.Result → Bool
  | .value x =>
    match a with
    | .equals => decide (x.payload.family ≠ .duration)
    | .duration =>
      match x.payload with
      | .duration d => TemporalHelpers.check x.payload .duration (d.fields.map Literal.integer)
      | _ => false
    | .primitive => false
  | _ => match a with
    | .primitive => true
    | _ => false

variable {S : Type}

structure Pair (r : Realm) (w : World S) (x : ISO.Reading) (i j : ObjectId) : Prop where
  fresh : i ≠ j
  first : Ready r w x.payload.family i
  second : Ready r w x.payload.family j
  left : w.internal i = some x.payload
  right : w.internal j = some x.payload

inductive Asserted (r : Realm) (w : World S) : Assertion → ISO.Result → Prop where
  | sameBool : Asserted r w .primitive (.equality b)
  | sameSign : n = -1 ∨ n = 0 ∨ n = 1 → Asserted r w .primitive (.comparison n)
  | equals : Pair r w x i j → Lookup r w i → x.payload.family ≠ .duration →
      TemporalInvalid.Enters ⟨x.payload.family,.equals⟩ w i [.object j] →
      x.same x = true → Asserted r w .equals (.value x)
  | duration : Pair r w ⟨.duration d,zone⟩ i j →
      Matches (.duration d) .duration (d.fields.map Literal.integer) →
      Asserted r w .duration (.value ⟨.duration d,zone⟩)

variable {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j k : ObjectId} {xs : Bag} {v : Payload} {out : ISO.Result}
  {strict : Bool}

theorem pair {x : ISO.Reading} (left : Fresh r w x u) (between : u.extendsHeap z)
    (right : Fresh r z x t) : ∃ i j, Pair r t x i j := by
  obtain ⟨i,_,a,first⟩ := left.readable
  obtain ⟨j,new,b,second⟩ := right.readable
  obtain ⟨_,_,state⟩ := right
  have ext := state.2.2.2.2.2.2
  have support := World.append between ext
  refine ⟨i,j,?_,a.preserved support,b,?_,second⟩
  · obtain ⟨_,_,_,_,node⟩ := a
    intro same
    have old := (between.2 _ _ node).1
    rw [same,new] at old
    cases old
  · obtain ⟨_,_,_,_,node⟩ := a
    exact (support.2 _ _ node).2.trans first

theorem observed {a : Assertion} (yes : Equality r t) (ok : agrees a out = true)
    (left : Returned r w out u) (between : u.extendsHeap z)
    (right : Returned r z out t) : Asserted r t a out := by
  cases left with
  | primitive => cases a <;> first | exact .sameBool | cases ok
  | sign h => cases a <;> first | exact .sameSign h | cases ok
  | @value x u l =>
    cases right with
    | value q =>
      obtain ⟨i,j,p⟩ := pair l between q
      cases a with
      | primitive => cases ok
      | equals =>
        have able : x.payload.family ≠ .duration := of_decide_eq_true ok
        exact .equals p (yes.get p.first able) able (TemporalInvalid.enters p.first _)
          (ISO.same_iff.mpr ⟨rfl,.inr rfl⟩)
      | duration =>
        obtain ⟨val,zone⟩ := x
        cases val <;> first | exact .duration p (TemporalHelpers.matches_check ok) | cases ok

end JsProof.Test262.TemporalOptional
