import ObjectIntlTemporalOverlapDecision
import ObjectIntlDatePlainArray
import Test262IntlTemporalEraInput
import Test262JSONWriteHeap

/-!
The call observes either localized text or JSON of ordinary fresh parts.
Materialize indices, the Array tag and each property descriptor. Identical
endpoints generate only shared sources. JSON heap IDs are internal to one
call because no identity escapes JSON.stringify.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalOverlap
open Values (Text Number)
open Objects


open Intl.TemporalOverlap
open IntlTemporalEra (Form)
open Intl.Options (ascii)

open Intl.DatePlain (Entry render ids text)

def component (pair : Bool) (p : Entry) : Object :=
  let original := Intl.DatePlain.record p
  {original with prototype:=some 0,properties:=original.properties ++
    if pair then [(Intl.Options.field "source",.fresh (text (ascii "shared")))] else []}

def image (pair : Bool) (xs : List Entry) : Heap Unit :=
  let a := ArrayJoin.Dense.array id (ids 3 xs)
  ⟨[({} : Object), {prototype:=some 0}, {a with prototype:=some 1}] ++ xs.map (component pair),()⟩

def Serialized (pair : Bool) (xs : List Entry) (out : Text) :=
  let h := image pair xs
  ∃ final, JSONWrite.Starts (JSONWriteHeap.world h) 3 {} 0 h (.object 2)
    (.normal (some out),final)

theorem stable {pair xs a b} (one : Serialized pair xs a) (two : Serialized pair xs b) :
    a = b := by
  obtain ⟨_,first⟩ := one
  obtain ⟨_,last⟩ := two
  have both := JSONWrite.unique first last
  cases both
  rfl

def Encodes (m : Form) (xs : List Entry) (out : Text) :=
  if m.parts then Serialized m.range xs out else out = render xs

theorem deterministic {m xs a b} (one : Encodes m xs a) (two : Encodes m xs b) : a = b := by
  unfold Encodes at one two
  cases eq : m.parts <;> rw [eq] at one two
  · exact Eq.trans one (Eq.symm two)
  · exact stable one two

inductive Active : Request → Prop where
  | base (s) : Active (full s)
  | monthDay : Active monthDayRequest
  | yearMonth : Active yearMonthRequest
  | time : Active unzonedRequest

theorem refActive (r : Reference) : Active r.point := by
  cases r with
  | date s => exact .base s
  | wallTime => exact .time

theorem active {s k req} (ok : target s k = some req) : Active req := by
  rcases complete s k with miss|same|⟨a,hit,sep⟩
  · rw [miss] at ok;cases ok
  · rw [same] at ok;cases ok;exact refActive _
  · rw [hit] at ok;cases ok
    rcases sep with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact .yearMonth
    · exact .monthDay
    · exact .time

structure Service (m : Form) where
  data : Data
  rows : Request → List Entry
  fits : ∀ r, Active r → (rows r).length ≤ 4096 ∧ Encodes m (rows r) (data.display r)
  smaller : Shorter data

theorem result {m s k} (h : Service m) :
    run h.data s k = .typeError ∧ project s k = none ∨
    ∃ r, target s k = some r ∧ run h.data s k = .normal (h.data.display r) ∧
      Encodes m (h.rows r) (h.data.display r) := by
  cases found : target s k with
  | none =>
    have bad : run h.data s k = .typeError := by rw [run,found]
    exact .inl ⟨bad,(raises ..).mp bad⟩
  | some r =>
    exact .inr ⟨r,rfl,by rw [run,found],(h.fits r (active found)).2⟩

end JsProof.Test262.IntlTemporalOverlap
