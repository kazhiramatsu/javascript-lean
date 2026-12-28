import Test262TemporalNumericEntry

/-!
Read every number through the actual dense array. The lexical
iteration binding shadows a possible top-level const arg only while
the body runs. A new comparison operand can be allocated on each call.
Each failed conversion must leave the heap unchanged before the
exception object is made in the calling realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalNumeric
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)

variable {S : Type} {r : Realm} {w u t : World S} {x : V} {p : Program}
  {s : Site} {e : TypeErrorInfo} {i : ObjectId} {a : Attempt}
  {b : Option Fixture} {strict : Bool}

def resolve (outer : Option Number) (localArg : Option V) : Option V :=
  localArg.or (outer.map number)

theorem shadows (outside : Option Number) (v : V) :
    resolve outside (some v) = some v ∧ resolve outside none = outside.map number := ⟨rfl,rfl⟩

def isNumber : V → Bool
  | .primitive (.number _) => true
  | _ => false

theorem numbers (xs : List Number) : (xs.map number).all isNumber = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

def Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (s : Site)
    (i : ObjectId) (x : V) (a : Attempt) (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target ∧ r.calls r.fn = true ∧
    ∃ z k, Entry r s w i x a z ∧ route s = some k ∧
      Like.Rejected k x z.heap ∧ TemporalTypes.Caught r e z t .type

def Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (i : ObjectId) (x : V) (w t : World S) :=
  (∃ n, x = number n) ∧ resolve p.outer (some x) = some x ∧
    TemporalInfinity.Sequence (Call strict r e p.site i x) p.attempts w t ∧
    resolve p.outer none = p.outer.map number

theorem body (strict : Bool) (live : Global r e p.site w)
    (shared : Shared r w p.site p.binding i) (ok : Checked p) (num : isNumber x = true) :
    ∃ t, Body strict r e p i x w t ∧ w.extendsHeap t := by
  have num' : ∃ n, x = number n := by
    unfold isNumber at num
    split at num
    · exact ⟨_,rfl⟩
    · cases num
  obtain ⟨n,rfl⟩ := num'
  obtain ⟨k,found⟩ := ok.routeOK
  have each : TemporalInfinity.Along (Call strict r e p.site i (number n)) p.attempts w := by
    intro a member u wu
    have g := live.preserved wu
    obtain ⟨z,call,uz⟩ := entry g.site (shared.preserved wu) (ok.admitted a member) (number n)
    obtain ⟨t,caught,zt⟩ := TemporalTypes.caught (g.preserved uz) .type
    exact ⟨t,⟨g.site.resolved strict,g.site.callable,z,k,call,found,Like.number k n z.heap,caught⟩,
      World.append uz zt⟩
  obtain ⟨t,seq,wt⟩ := TemporalInfinity.sequenceAt each 0
  exact ⟨t,⟨⟨_,rfl⟩,rfl,seq,rfl⟩,wt⟩

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program) (w t : World S) :=
  ∃ i u j z, TemporalInvalid.Setup r w p.binding i u ∧
    TemporalTypes.Literal r u (p.numbers.map number) j z ∧
    TemporalTypes.Walk (Body strict r e p i) j p.numbers.length z 0 (p.numbers.map number) t ∧
    w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
    Global r e p.site w → ∃ t, Executed strict r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r e w g
  obtain ⟨i,u,start,ready,wu⟩ := TemporalInvalid.setup r w (s := p.site) (b := p.binding) h.setup
  have small : (p.numbers.map number).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact h.small
  obtain ⟨j,z,arr,items,uz⟩ := TemporalTypes.literal r u small
  rw [List.length_map] at items
  have wz := World.append wu uz
  obtain ⟨t,steps,zt⟩ := TemporalTypes.walk (Body strict r e p i) isNumber items
    (fun _ _ zv => body strict (g.preserved (World.append wz zv))
      (ready.preserved (World.append uz zv)) h) (numbers p.numbers)
  exact ⟨t,i,u,j,z,start,arr,steps,World.append wz zt⟩

theorem realized (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executed strict r e p w t := by
  obtain ⟨r,e,w,g⟩ := TemporalTypes.possible p.site
  obtain ⟨_,run⟩ := h.2 Unit _ _ w g
  exact ⟨_,_,_,_,g,run⟩

end JsProof.Test262.TemporalNumeric
