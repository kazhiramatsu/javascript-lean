import Test262IntlTemporalLimitLayout

/-!
Soundness under arbitrary additional locale records. The range callback
requires exact origin equality. The two-arm disjunction evaluates its
second search only when the first search returned false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Intl.NumberSpan (Item)
open Intl.TemporalWall (render heap included)

structure Layout (c : Calendar) (pair : Bool) (s : Shape) (hi : Bool)
    (xs : List Item) : Prop where
  size : xs.length ≤ Arrays.maxLength
  visible : dateRows xs = layout c pair s hi

theorem defaultLayout (c pair s hi) : Layout c pair s hi (layout c pair s hi) := by
  cases c <;> cases pair <;> cases s <;> cases hi <;> exact ⟨by decide +kernel,by kernel_rfl⟩

abbrev Output := Shape → Bool → List Item

def Layouts (c : Calendar) (pair : Bool) (out : Output) :=
  ∀ s h, Layout c pair s h (out s (h && !pair))

theorem layouts (c pair) : Layouts c pair (layout c pair) := by
  intro s h
  cases pair with
  | true => exact defaultLayout c true s h
  | false => cases h <;> exact defaultLayout c false s _

inductive Evaluated (m : Form) (xs : List Item) : Expect → Prop
  | present : m.parts = false → included (render xs) left = .flag true →
      Evaluated m xs (.contains left otherwise)
  | alternate : m.parts = false → included (render xs) left = .flag false →
      included (render xs) right = .flag true →
      Evaluated m xs (.contains left (some right))
  | found {q : Query} : m.parts = true → q.pair = m.range →
      Scanned (heap m.range xs) q 0 xs (some answer) →
      NumericText.Converts answer n → Compares n a b → Evaluated m xs (.equals q a b)

def checkResult (m : Form) (out : Output) (k : Step) := out k.kind (k.high && !m.range)

theorem covered {c pair xs} (k : Step) (legal : Requested k)
    (ok : Layout c pair k.kind k.high xs) :
    find (selector pair k) xs = some (displayed c k) := by
  rw [← retained (marked pair k),ok.visible]
  exact select c pair k legal

theorem both {c} {m : Form} {xs} (k : Step) (legal : Requested k)
    (ok : Layout c m.range k.kind k.high xs) :
    Evaluated m xs (required m k) := by
  have reading := covered k legal ok
  have found := inString (a:=fill c k.column) (b:=numeral k) reading
  rw [required]
  cases mode : m.parts with
  | true =>
    have exactPair : (selector m.range k).pair = m.range := by
      cases m with | mk pair p => cases pair <;> rfl
    have scan := looked (selector m.range k) ok.size
    rw [exactPair,reading] at scan
    exact .found mode exactPair scan ((NumericText.toNumber_iff ..).mp (converts ..)) (agrees k)
  | false =>
    rw [numeral,result] at found
    cases branch : k.low with
    | false =>
      rw [branch,ite_eq_right (by decide : false ≠ true)] at found
      exact .present mode found
    | true =>
      rw [branch,ite_eq_left rfl] at found
      let value := (Strings.Occurrence.first (render xs) (decimal k.amount)
        (Strings.Search.clamp (render xs) .nan)).isSome
      have known : included (render xs) (decimal k.amount) = .flag value := rfl
      cases b : value with
      | false => rw [b] at known;exact .alternate mode known found
      | true => rw [b] at known;exact .present mode known

end JsProof.Test262.IntlTemporalLimit
