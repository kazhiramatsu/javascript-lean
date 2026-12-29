import Test262IteratorZipBasicPadding

/-!
The source identity is opaque after the object check. Only the
acquired records and their insertion-ordered keys are passed to the
padding phase. A representative of the appropriate width is enough
by the successful padding replacement theorems.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)

def resolve (keyed : Bool) (n : Nat) (trial : Trial) : Option (Zip.Config × Memory) := do
  let m := IteratorZip.method keyed
  guard (Indexed.read initial ctor (key m.key) = some (.object m.id))
  let (id,h) := initial.allocate root
  let (opt,t) ← options keyed n h trial
  let (.normal cfg,u) ← Zip.configure hooks t (.object id) opt | none
  return (cfg,u)

def work (keyed : Bool) (cfg : Zip.Config) (h : Memory) (rs : Zip.Members) :
    Option (Outcome State (List Zip.Lane)) :=
  if keyed then
    match cfg.padding with
    | none => some (.normal (Zip.unpadded (rs.map Prod.snd)),h)
    | some p => do Zip.protect hooks (rs.map Prod.snd) (← Zip.keyedPadding access p rs h)
  else Zip.pads hooks symbol (rs.map Prod.snd) h cfg.padding

theorem work_same {keyed cfg h rs xs t}
    (ran : work keyed cfg h rs = some (.normal xs,t))
    (other : Zip.Members) (same : other.map Prod.fst = rs.map Prod.fst) :
    ∃ ys, work keyed cfg h other = some (.normal ys,t) ∧
      Zip.paddings ys = Zip.paddings xs := by
  have len := congrArg List.length same
  rw [List.length_map,List.length_map] at len
  have width : (other.map Prod.snd).length = (rs.map Prod.snd).length := by
    rw [List.length_map,List.length_map,len]
  cases keyed with
  | false => exact Zip.same_padding ran _ width
  | true =>
    rw [work,ite_eq_left rfl] at ran ⊢
    cases pad : cfg.padding with
    | none =>
      rw [pad] at ran
      cases ran
      exact ⟨_,rfl,by rw [Zip.empty_pads,Zip.empty_pads,width]⟩
    | some id =>
      rw [pad] at ran
      obtain ⟨out,got,safe⟩ := unpack ran
      have ok := Zip.success_path safe
      cases ok
      obtain ⟨ys,opened,eq⟩ := Zip.same_keyed_padding got other same
      exact ⟨ys,repack opened rfl,eq⟩

def callback (j : Nat) : Callback → V
  | .absent => .undef
  | .constant v => v
  | .indexed n v => if j = n then v else .undef
  | .numbers base => num (base+j)
  | .label front => .primitive (.text (front ++ (Nat.toDigits 10 j).map Char.toNat))

def expected (trial : Trial) (n : Nat) : List V :=
  (List.range n).map fun j => callback j trial.callback

def placeholder (k : Key) : Key × Record := (k,⟨0,.undef⟩)

def samples (keyed : Bool) (n : Nat) := (rowKeys keyed n).map placeholder

theorem sample_keys (keyed n) : (samples keyed n).map Prod.fst = rowKeys keyed n := by
  rw [samples]
  generalize rowKeys keyed n = ks
  induction ks with
  | nil => rfl
  | cons k ks ih => exact congrArg (List.cons k) ih

def complete (n : Nat) : Padding → Memory → Bool
  | .numbers base,h =>
    match h.extra.generator with
    | some g => decide (g.base = base ∧ g.index = n ∧ g.closed = true)
    | none => false
  | _,h => h.extra.generator.isNone

def check (keyed : Bool) (mode : Mode) (trial : Trial) (n : Nat) : Bool :=
  match resolve keyed n trial with
  | none => false
  | some (cfg,h) =>
    match work keyed cfg h (samples keyed n) with
    | some (.normal xs,t) => decide (cfg.mode = mode) && decide (t.extra.failed = false) &&
      complete n trial.padding t && decide (Zip.paddings xs = expected trial n)
    | _ => false

def Prepared (keyed : Bool) (mode : Mode) (trial : Trial) (n : Nat) : Prop :=
  IteratorDraft.Installed (IteratorZip.method keyed) ∧
    ∃ (cfg : Zip.Config) (h t : Memory), resolve keyed n trial = some (cfg,h) ∧ cfg.mode = mode ∧
      t.extra.failed = false ∧ complete n trial.padding t = true ∧
      ∀ rs : Zip.Members, rs.map Prod.fst = rowKeys keyed n →
        ∃ ys, work keyed cfg h rs = some (.normal ys,t) ∧ Zip.paddings ys = expected trial n

theorem checked {keyed mode trial n} (ok : check keyed mode trial n = true) :
    Prepared keyed mode trial n := by
  rw [check] at ok
  split at ok
  · contradiction
  next cfg h start =>
    split at ok
    next xs t run =>
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
      refine ⟨IteratorDraft.installed _,cfg,h,t,start,of_decide_eq_true ok.1.1.1,
        of_decide_eq_true ok.1.1.2,ok.1.2,?_⟩
      intro rs keys
      obtain ⟨ys,ran,eq⟩ := work_same run rs (keys.trans (sample_keys _ _).symm)
      exact ⟨_,ran,eq.trans (of_decide_eq_true ok.2)⟩
    · contradiction

end JsProof.Test262.IteratorZipBasic
