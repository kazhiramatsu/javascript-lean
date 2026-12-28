import Test262IteratorReentryRun

/-!
Only the 2026 case is a countable Test262 pass. The 2025 result
is derived from that case and kept in the full-source proposition.
It must retain the update to nested performed before the throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)

def Earlier (p : Program) : Prop :=
  ∃ c w, prepare p = some (c,w) ∧
    resume25 c w = some (.typeError,Indexed.stopped (mark w)) ∧
    (Indexed.stopped (mark w)).heap.extra.read "nested" = some (flag true) ∧
    (Indexed.stopped (mark w)).cursor.source = none

theorem Accepted.earlier {p z} (ok : Accepted p z) : Earlier p := by
  obtain ⟨c,w,_,_,_,made,pulled,_⟩ := ok
  obtain ⟨valid,_,_,first,_⟩ := prepared made
  obtain ⟨method,_,step,_⟩ := pulled.stepped
  exact ⟨_,_,made,older valid first method step⟩

theorem Accepted.key {p z} (ok : Accepted p z) (k : p.method.kind = .key)
    (nonempty : 0 < ArraySearch.toLength (ArraySearch.truncate p.size)) :
    ∃ c w t, prepare p = some (c,w) ∧ Pulled c w (Indexed.number 0) t ∧
      t.heap.extra.read "nestedKey" = some (Indexed.number 0) ∧ t.cursor.index = 1 := by
  obtain ⟨c,w,v,t,_,made,pulled,_⟩ := ok
  obtain ⟨valid,zero,kind,first,size⟩ := prepared made
  obtain ⟨_,j,step,seen⟩ := pulled.stepped
  have lt : w.cursor.index < bound c := by rw [zero,bound,size];exact nonempty
  obtain ⟨idx,inner,outer,_⟩ := same_index valid (kind.trans k) lt first step
  cases seen.deterministic outer
  rw [zero] at inner idx
  refine ⟨_,_,_,made,?_,inner,idx⟩
  rw [zero] at pulled
  exact pulled

theorem length_literal {c w i n t} (ok : (live c).length w i = some (n,t)) : n = bound c := by
  obtain ⟨_,ran,rfl,_⟩ := measured ok
  obtain ⟨_,called,_⟩ := accessed ran
  unfold body at called
  split at called
  next =>
    obtain ⟨_,_,nested⟩ := unpack called
    obtain ⟨_,_,_,_,_,rfl,_⟩ := recursion nested
    rfl
  next =>
    obtain ⟨_,_,eq⟩ := unpack called
    cases eq
    rfl

theorem preserves_slot {c : Context} {w t : Level} {j}
    (valid : w.cursor.source = some c.owner) (k : w.cursor.kind = .key)
    (has : w.cursor.index < bound c)
    (first : w.heap.extra.read "nested" = some (flag false))
    (step : Indexed.Step (live c) w (j,t)) :
    t.cursor.source = some c.owner ∧ t.cursor.kind = .key := by
  obtain ⟨u,size,_,ran,_⟩ := contrast valid first step
  obtain ⟨_,_,_,inner,_,_,eq,_⟩ := recursion ran
  obtain ⟨_,_,len,small⟩ := length_taken (w := mark w) valid inner
  obtain ⟨rfl,rfl⟩ := quiet len
  have outer := congrArg (fun a => a.2.cursor)
    (step.unique (Indexed.key_effect k valid size has (ArraySearch.length_bounded _)))
  have nested := congrArg (fun a => a.2.cursor)
    (inner.unique (Indexed.key_effect k valid len has small))
  change t.cursor = (Indexed.advance u w.cursor.index).cursor at outer
  dsimp only at nested
  rw [outer,eq]
  dsimp only [Indexed.advance,write]
  rw [nested]
  exact ⟨valid,k⟩

theorem Accepted.keyHistory {p z} (ok : Accepted p z) (k : p.method.kind = .key)
    (long : 1 < ArraySearch.toLength (ArraySearch.truncate p.size)) :
    ∃ c w t, prepare p = some (c,w) ∧ Pulled c w (Indexed.number 0) t ∧
      t.heap.extra.read "nestedKey" = some (Indexed.number 0) ∧
      Pulled c (write t "outerKey" (Indexed.number 0)) (Indexed.number 1) z ∧
      t.cursor.index = 1 ∧ z.cursor.index = 2 := by
  obtain ⟨c,w,v,t,r,made,pulled,_,_,again,_⟩ := ok
  obtain ⟨valid,zero,kind,first,size⟩ := prepared made
  obtain ⟨_,j,step,seen⟩ := pulled.stepped
  have lt : w.cursor.index < bound c := by
    rw [zero,bound,size];exact Nat.lt_trans (by decide : 0 < 1) long
  obtain ⟨idx,inner,outer,_⟩ := same_index valid (kind.trans k) lt first step
  obtain ⟨src,key⟩ := preserves_slot valid (kind.trans k) lt first step
  cases seen.deterministic outer
  rw [zero] at idx inner pulled again
  let w₁ := write t "outerKey" (Indexed.number 0)
  have atOne : w₁.cursor.index = 1 := idx
  obtain ⟨_,_,next,read⟩ := again.stepped
  obtain ⟨n,u,len,_⟩ := length_taken (w := w₁) src next
  have before : w₁.cursor.index < n := by
    rw [atOne,length_literal len,bound,size];exact long
  obtain ⟨last,created⟩ := Indexed.selected_index (w := w₁) next key src len before
  cases read.deterministic (created.reads getter).1
  have one : (write t "outerKey" (Indexed.number 0)).cursor.index = 1 := idx
  rw [one] at again
  exact ⟨_,_,_,made,pulled,inner,again,idx,last.trans (congrArg Nat.succ atOne)⟩

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : Level) := Accepted p z ∧ Earlier p
variable {p : Program} {z h : Level}

theorem run_iff : p.run = some z ↔ Passed p z := by
  rw [accepted_iff]
  exact ⟨fun ok => ⟨ok,ok.earlier⟩,And.left⟩

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorReentry
