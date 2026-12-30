import Test262SmStrictBindingsFunction
import Test262SmStrictShrinkObserve

/-!
The two function environments shadow separate names. The second is tested against a same-name mutable global. The error harness is a disjoint state projection because neither function identity is passed to its handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictBindings
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open Objects.TopLevel (Env Goal Cell)
open Negative.Bindings (Parameter boundNames)


def declaration (m : Bool) : Option Env := do
  let a ← base.declare (.script m) (key "f") .variable
  let b ← a.declare (.script m) (key "assignSelf") .variable
  b.declare (.script m) (key "f2") .variable

def body (m : Bool) (outer : Env) (inner : String) (f : Nat) (v : V) :=
  immutableName m (setup outer (key inner) (.object f) false) (key inner) v

theorem body_result (m env name i v) :
    body m env name i v =
      some ((if m then Objects.Completion.typeError else .normal v),
        setup env (key name) (.object i) false) :=
  (immutable m env _ (.object i) v).body

def first := allocate FunctionNew.start "assignSelfStrict" 0
def second := allocate first.2 "assignSelf" 0

def runSelf (m : Bool) (p : Self) : Option Env := do
  let env ← declaration m
  let a ← env.assign (.script m) (key "f") (.object first.1)
  let .object f ← a.read (.script m) (key "f") | none
  guard (decide (f = first.1))
  let (.typeError,_) ← body true a "assignSelfStrict" f (num p.first) | none
  let _ ← SmStrictShrink.catches HarnessSelf.initial
  let b ← a.assign (.script m) (key "assignSelf") (num p.outer)
  let c ← b.assign (.script m) (key "f2") (.object second.1)
  let .object g ← c.read (.script m) (key "f2") | none
  guard (decide (g = second.1))
  let (.normal _,_) ← body m c "assignSelf" g (num p.second) | none
  let v ← c.read (.script m) (key "assignSelf")
  guard (decide (v = num p.outer))
  guard (decide (v = num p.expected))
  pure c

structure SelfRun (m : Bool) (p : Self) (t : Env) : Prop where
  mode : m = false
  built : Made FunctionNew.start "assignSelfStrict" 0 first.1 first.2
  again : Made first.2 "assignSelf" 0 second.1 second.2
  strictCall : ∃ env a, declaration m = some env ∧
    env.assign (.script m) (key "f") (.object first.1) = some a ∧
    a.read (.script m) (key "f") = some (.object first.1) ∧
    Shadow true a (key "assignSelfStrict") (.object first.1) (num p.first) .typeError ∧
    (∃ w, SmStrictShrink.Caught HarnessSelf.initial w) ∧
    ∃ b, a.assign (.script m) (key "assignSelf") (num p.outer) = some b ∧
      b.assign (.script m) (key "f2") (.object second.1) = some t
  fetch : t.read (.script m) (key "f2") = some (.object second.1)
  looseCall : Shadow false t (key "assignSelf") (.object second.1) (num p.second)
    (.normal (num p.second))
  preserved : t.read (.script m) (key "assignSelf") = some (num p.outer)
  answer : num p.outer = num p.expected

theorem ranSelf {m p t} (ok : runSelf m p = some t) : SelfRun m p t := by
  obtain ⟨env,dh,ok⟩ := unpack ok
  obtain ⟨a,ah,ok⟩ := unpack ok
  obtain ⟨f,readFirst,ok⟩ := unpack ok
  cases f with
  | object i =>
    obtain ⟨_,yes,ok⟩ := unpack ok
    have fi : i = first.1 := of_decide_eq_true (guarded yes)
    rw [fi] at ok readFirst
    obtain ⟨⟨_,_⟩,strict,ok⟩ := unpack ok
    rw [body_result] at strict
    cases strict
    obtain ⟨w,caught,ok⟩ := unpack ok
    obtain ⟨b,bh,ok⟩ := unpack ok
    obtain ⟨c,ch,ok⟩ := unpack ok
    obtain ⟨g,readSecond,ok⟩ := unpack ok
    cases g with
    | object j =>
      obtain ⟨_,yes,ok⟩ := unpack ok
      have gj : j = second.1 := of_decide_eq_true (guarded yes)
      rw [gj] at ok readSecond
      obtain ⟨⟨k,_⟩,loose,ok⟩ := unpack ok
      rw [body_result] at loose
      cases m with
      | true => cases loose;cases ok
      | false =>
        cases loose
        obtain ⟨v,read,ok⟩ := unpack ok
        obtain ⟨_,expect,ok⟩ := unpack ok
        obtain ⟨_,actual,ok⟩ := unpack ok
        cases ok
        have same : v = num p.outer := of_decide_eq_true (guarded expect)
        have ans : v = num p.expected := of_decide_eq_true (guarded actual)
        rw [same] at read
        exact ⟨rfl,made ..,made ..,⟨env,a,dh,ah,readFirst,immutable true ..,
          ⟨w,SmStrictShrink.caught caught⟩,b,bh,ch⟩,readSecond,immutable false ..,read,same.symm.trans ans⟩
    | _ => cases ok
  | _ => cases ok

end JsProof.Test262.SmStrictBindings
