import Test262TypedLocaleResizeFlow
import Test262TypedLocaleResizeRealm

/-!
The two overridden loops use separate fresh buffers. A lexical counter
fires before invoking the saved method on the second non-nullish cell.
For a shrinking fixed view the subsequent reads are invalidated. A
length-tracking view consults its live extent for each Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

def area (fixed : Bool) : Region := ⟨0,if fixed then some 4 else none⟩
def blank (e : Element) := extent e 4 DataViews.zeros

def Hook.plan (h : Hook) (fixed : Bool) : Plan :=
  ⟨area fixed,IteratorStable.empty 4,some h.target⟩

def Hook.ok (h : Hook) (fixed : Bool) :=
  decide (h.target ≤ 8 ∧ 2 ≤ written 0 h.result ∧ h.result.length = 4) &&
  check (h.plan fixed) (some h.result)

structure Turn (locale : Locale) (args : List V) (fixed : Bool)
    (h : Hook) (le : Bool) (e : Element) : Prop where
  valid : ((area fixed).view e).offset % e.bytes = 0 ∧
    ((area fixed).view e).Fits (4*e.bytes)
  count : h.result.length = 4
  invoked : 2 ≤ written 0 h.result
  observed : Observed (h.plan fixed) e le (blank e) locale args (some h.result)
  effect : OneResize (h.plan fixed) e le (blank e) h.target
  complete : Resizable.Resize 0 (blank e) (h.target*e.bytes) true
    (true,(h.plan fixed).physical e (blank e) (written 0 h.result))

theorem turn {fixed : Bool} {h : Hook} {locale : Locale}
    (ok : h.ok fixed = true) (agrees : Agrees locale) (args : List V) (le : Bool) (e : Element) :
    Turn locale args fixed h le e := by
  rw [Hook.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ready : (h.plan fixed).ready := ok.1.1
  have image : Image e le (h.plan fixed).initial (blank e) :=
    IteratorStable.empty_image e le (show 4 ≤ 8 by decide)
  have once := single (p:=h.plan fixed) (n:=h.target) image ready rfl
  have fits : (area fixed).endPos ≤ 4 := by cases fixed <;> decide
  refine ⟨IteratorResize.construct fits e,ok.1.2.2,ok.1.2.1,
    run image ready agrees ok.2 args,once,?_⟩
  rw [once.once _ ok.1.2.1]
  exact once.call

-- Pair identities denote the two callable bindings. Other objects in a
-- turn are fresh and cannot escape the chosen syntax.
structure Methods where
  numeric : ObjectId
  bigint : ObjectId

def saved : Methods := ⟨Realm.saved,Realm.other⟩
def installed (i : Nat) : Methods := ⟨Realm.fresh i,Realm.fresh i+1⟩

inductive Turns (strict : Bool) (locale : Locale) (args : List V)
    (fixed : Bool) (h : Hook) (le : Bool) :
    Nat → Methods → List Element → Nat → Methods → Prop where
  | done : Turns strict locale args fixed h le k old [] k old
  | next : Realm.Installs strict locale k →
      Realm.Writes old.numeric old.bigint (installed k).numeric (installed k).bigint →
      Turn locale args fixed h le e →
      Turns strict locale args fixed h le (k+1) (installed k) rest j last →
      Turns strict locale args fixed h le k old (e::rest) j last

theorem turns (strict : Bool) {locale : Locale} (agrees : Agrees locale)
    (args : List V) {fixed : Bool} {h : Hook} (ok : h.ok fixed = true) (le : Bool)
    (k : Nat) (old : Methods) (es : List Element) :
    ∃ j last, Turns strict locale args fixed h le k old es j last := by
  induction es generalizing k old with
  | nil => exact ⟨_,_,.done⟩
  | cons e es ih =>
    obtain ⟨j,last,more⟩ := ih (k+1) (installed k)
    exact ⟨j,last,.next (Realm.installs _ _ _) (Realm.writes _ _ _ _)
      (turn ok agrees args le e) more⟩

def Restored (strict : Bool) (locale : Locale) (args : List V)
    (a b : Hook) (le : Bool) (es : List Element) :=
  ∃ i next j last, Turns strict locale args true a le 0 saved es i next ∧
    Turns strict locale args false b le i next es j last ∧
    Realm.Writes last.numeric last.bigint saved.numeric saved.bigint

theorem restored (strict : Bool) {locale : Locale} (agrees : Agrees locale)
    (args : List V) {a b : Hook} (first : a.ok true = true)
    (second : b.ok false = true) (le : Bool) (es : List Element) :
    Restored strict locale args a b le es := by
  obtain ⟨i,next,done⟩ := turns strict agrees args first le 0 saved es
  obtain ⟨j,last,more⟩ := turns strict agrees args second le i next es
  exact ⟨i,next,j,last,done,more,Realm.writes _ _ _ _⟩
end JsProof.Test262.TypedLocaleResize
