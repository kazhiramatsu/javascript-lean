import Test262IntlCaseDottedRead
import Test262IntlCaseDottedRun
import Test262Reflexivity

/-!
The literals, length assertion and all three loop traversals share
one parsed program. Split the verification term across independent
scalar checks without weakening the final full-source statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values Objects


open Intl.Locales (text)
open ArrayCallback.Dense (buffer start)
open Strings.SpecialCase.Dot (Gap)
abbrev Program := Body IntlCase.Trial
def parse : Tokens → Option Program := read IntlCase.row

def header (p : Program) := IntlCase.acceptable p.initial && IntlCase.acceptable p.second &&
  decide (p.entries.length = p.count) && decide (0 < p.count ∧ p.count ≤ 64)
def verify (p : Program) := header p && p.entries.all acceptable

namespace Split
def done (xs : List Text) := xs.all acceptable = true
theorem nil : done [] := rfl
theorem cons (x : Text) (tail : List Text)
    (h : acceptable x = true) (r : done tail) : done (x::tail) :=
  (Bool.and_eq_true _ _).mpr ⟨h,r⟩
theorem finish (p : Program) (ready : header p = true) (ok : done p.entries) :
    verify p = true := (Bool.and_eq_true _ _).mpr ⟨ready,ok⟩
end Split

def tableValues (p : Program) := p.entries.map text
def Traverse (p : Program) := ∀ {S : Type} (call : Calls S) (h : Heap S) (i : Nat)
  (proto : Option ObjectId), h.node i = some (buffer proto (tableValues p)) →
  ∀ g : Gap, Loop call h i p.count g 0 p.entries

structure Passed (p : Program) : Prop where
  first : IntlCase.Answer p.initial
  second : IntlCase.Answer p.second
  length : p.entries.length = p.count
  positive : 0 < p.count
  contexts : Gap.empty.between = [] ∧ Gap.below.between = [0x323] ∧
    Gap.oblique.between = [0xd800,0xddfd]
  trace : Traverse p
  witness : ∀ (call : Calls Unit) (g : Gap),
    Loop call ⟨[buffer none (tableValues p)],()⟩ 0 p.count g 0 p.entries

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,header,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,eq⟩,pos,small⟩,seen⟩ := ok
  have len : (tableValues p).length = p.count := (List.length_map _).trans eq
  have all : Traverse p := by
    intro S call h i proto node g
    have bound : (tableValues p).length ≤ Arrays.maxLength := by
      rw [len];exact Nat.le_trans small (by decide)
    have walk := loop (call:=call) node bound (start _) seen g
    rw [len] at walk
    exact walk
  exact ⟨IntlCase.answer a,IntlCase.answer b,eq,pos,⟨rfl,rfl,rfl⟩,all,
    fun call => all call ⟨[buffer none (tableValues p)],()⟩ 0 none rfl⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCaseDotted
