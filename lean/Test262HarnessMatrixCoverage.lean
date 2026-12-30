import Test262HarnessMatrixTrace

/-!
Check the coverage claim itself. Eight calls by themselves could
repeat a triple and omit another one. The source must supply a checked
row for every valuation of enumerable, writable and configurable.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

def matchesRow (e w c : Bool) (r : Row) : Bool :=
  decide (r.enumerable = e ∧ r.writable = w ∧ r.configurable = c)

def both (f : Bool → Bool) : Bool := f false && f true

def shape (p : Program) : Bool :=
  decide (p.rows.length = 8 ∧ p.body.requests.length = 8) &&
    both fun e => both fun w => both fun c => p.rows.any (matchesRow e w c)

def approved (p : Program) : Bool :=
  shape p && p.rows.all (checkRow p.body)

def Complete (p : Program) : Prop :=
  (p.rows.length = 8 ∧ p.body.requests.length = 8) ∧
  (∀ e w c, ∃ r ∈ p.rows, r.enumerable = e ∧ r.writable = w ∧ r.configurable = c) ∧
  ∀ r ∈ p.rows, Checked p.body r

theorem at_flag {f} (ok : both f = true) (b : Bool) : f b = true := by
  rw [both,Bool.and_eq_true] at ok
  cases b
  · exact ok.1
  · exact ok.2

theorem found {f : Row → Bool} {rs} (ok : List.any rs f = true) :
    ∃ r ∈ rs, f r = true := by
  induction rs with
  | nil => cases ok
  | cons r rs ih =>
    change (f r || rs.any f) = true at ok
    rw [Bool.or_eq_true] at ok
    cases ok with
    | inl first => exact ⟨r,.head _,first⟩
    | inr tail =>
      obtain ⟨a,mem,yes⟩ := ih tail
      exact ⟨a,.tail _ mem,yes⟩

theorem each {f : Row → Bool} {rs} (ok : List.all rs f = true) {r} (mem : r ∈ rs) :
    f r = true := by
  induction rs with
  | nil => cases mem
  | cons x xs ih =>
    change (f x && xs.all f) = true at ok
    rw [Bool.and_eq_true] at ok
    cases mem with
    | head => exact ok.1
    | tail _ tail => exact ih ok.2 tail

theorem complete {p} (ok : approved p = true) : Complete p := by
  rw [approved,Bool.and_eq_true,shape,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1.1,?_,?_⟩
  · intro e w c
    have has : p.rows.any (matchesRow e w c) = true :=
      at_flag (at_flag (at_flag ok.1.2 e) w) c
    obtain ⟨r,mem,yes⟩ := found has
    exact ⟨r,mem,of_decide_eq_true yes⟩
  · intro r mem
    exact checked (each ok.2 mem)

theorem every_triple {p : Program} (ok : Complete p) (e w c : Bool) :
    ∃ policy, Row.mk e w c policy ∈ p.rows ∧ Checked p.body ⟨e,w,c,policy⟩ := by
  obtain ⟨⟨x,y,z,order⟩,mem,he,hw,hc⟩ := ok.2.1 e w c
  change x = e at he
  change y = w at hw
  change z = c at hc
  subst x y z
  exact ⟨order,mem,ok.2.2 _ mem⟩

end JsProof.Test262.HarnessMatrix
