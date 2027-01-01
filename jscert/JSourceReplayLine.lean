import JSourceReplayFrame

/-! One shared state for all property observations. The exact key,
value and descriptor in Line are determined even if a certificate is
constructed twice using different proof terms. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


variable {p : Setup} {s : E .t_state} {l : E .t_object_loc}
  {k : Text} {v : Datum} {a : Assertion} {d : Option Descriptor}

def StringReplay.wrote (p : Setup) (k : Text) : Bool :=
  decide (p.write.map Prod.fst = some k)

theorem StringReplay.wrote_iff :
    StringReplay.wrote p k = true ↔ ∃ v, p.write = some (k,v) := by
  rw [StringReplay.wrote,decide_eq_true_iff]
  cases p.write with
  | none => simp
  | some pair =>
    obtain ⟨name,x⟩ := pair
    simp

theorem StringReplay.untouched :
    StringReplay.wrote p k = false ↔ StringReplay.Separate p k := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no name x same eq
    subst name
    exact no (StringReplay.wrote_iff.mpr ⟨x,same⟩)
  · intro sep h
    obtain ⟨x,w⟩ := StringReplay.wrote_iff.mp h
    exact sep _ _ w rfl

def StringReplay.lineGate (p : Setup) (a : Assertion) : Bool :=
  match StringReplay.resolved a with
  | none => false
  | some k =>
    StringReplay.covered k &&
      if StringReplay.wrote p k then !helper a else StringReplay.accepts a

structure StringReplay.Line (p : Setup) (s : E .t_state) (l : E .t_object_loc)
    (a : Assertion) (k : Text) (v : Datum) (d : Option Descriptor) : Prop where
  key : StringReplay.resolved a = some k
  value : StringReplay.value p a = some v
  observed : ∃ o, p.after.node freshId = some o ∧ o.own (.string k) = d
  post : StringReplay.LookupAt s l k d
  kind : (StringReplay.Separate p k ∧ StringReplay.Seen p a k v d) ∨
    (helper a = false ∧ p.write = some (k,v) ∧ d = some (.fresh (.primitive v)))

def StringReplay.Step (p : Setup) (s : E .t_state) (l : E .t_object_loc) (a : Assertion) : Prop :=
  ByteIndex.Checked p a ∧ ∃ k v d, StringReplay.Line p s l a k v d

theorem StringReplay.Line.unique {k' : Text} {v' : Datum} {d' : Option Descriptor}
    (x : StringReplay.Line p s l a k v d) (y : StringReplay.Line p s l a k' v' d') :
    k = k' ∧ v = v' ∧ d = d' := by
  have names := Option.some.inj (x.key.symm.trans y.key)
  subst k'
  obtain ⟨old,one,first⟩ := x.observed
  obtain ⟨new,two,second⟩ := y.observed
  have obj := Option.some.inj (one.symm.trans two)
  subst new
  exact ⟨rfl, Option.some.inj (x.value.symm.trans y.value),first.symm.trans second⟩

theorem StringReplay.line (f : StringReplay.Frame p s l) (checked : ByteIndex.Checked p a)
    (ok : StringReplay.lineGate p a = true) : StringReplay.Step p s l a := by
  refine ⟨checked,?_⟩
  rw [StringReplay.lineGate] at ok
  cases key : StringReplay.resolved a with
  | none => rw [key] at ok; contradiction
  | some name =>
    simp only [key,Bool.and_eq_true] at ok
    obtain ⟨word,test⟩ := ok
    cases w : StringReplay.wrote p name with
    | true =>
      rw [ite_eq_left w,Bool.not_eq_true'] at test
      obtain ⟨x,written⟩ := StringReplay.wrote_iff.mp w
      cases a with
      | verify => contradiction
      | same q expected =>
        obtain ⟨n,answer,got,_⟩ := checked
        have eq := Option.some.inj ((StringReplay.key_iff.mpr answer).symm.trans key)
        subst n
        obtain ⟨same,actual⟩ := StringReplay.read_own_value f.assigned written got
        subst x
        exact ⟨name,expected,_,key,rfl,actual,f.here written,.inr ⟨rfl,written,rfl⟩⟩
    | false =>
      rw [w,ite_eq_right (by decide)] at test
      have apart := StringReplay.untouched.mp w
      have read : StringReplay.Agreement p a := by
        cases a with
        | verify => exact StringReplay.verify f.created checked test
        | same q expected =>
          apply StringReplay.same f.created _ checked test
          intro nm eq
          exact Option.some.inj (key.symm.trans eq) ▸ apart
      obtain ⟨nm,x,desc,seen⟩ := read.2
      have eq := Option.some.inj (seen.sourceKey.symm.trans key)
      subst nm
      exact ⟨name,x,desc,key,seen.sourceValue,seen.descriptor,
        f.elsewhere apart word seen,.inl ⟨apart,seen⟩⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.wrote_iff
#print axioms JsProof.JSCert.Source.StringReplay.untouched
#print axioms JsProof.JSCert.Source.StringReplay.Line.unique
#print axioms JsProof.JSCert.Source.StringReplay.line
