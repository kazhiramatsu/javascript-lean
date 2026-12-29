import Test262ArraySpliceWritesRead
import Test262ArraySpliceWritesObserve

/-!
Two successful Script profiles. Each claim requires successful
preparation, normal splice completion and all subsequent assertions.
The mode does not affect the accepted successful data writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySpliceWrites
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto arrayCtor root)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get)
open Assign (lengthKey indexKey)
open Assignments (ascii)

def Ordinary.args (p : Ordinary) := [num 2,num 1,Objects.Value.primitive (.text p.inserted)]

def Ordinary.run (p : Ordinary) : Option Memory := do
  let h ← p.start
  let (i,t) ← cut h p.args
  p.flags t i

def Trapped.run (p : Trapped) : Option Memory := do
  let h ← p.start
  let (i,t) ← cut h [num 0]
  guard (decide (i = outer))
  guard (p.check t)
  return t

def verify (helper : Bool) : Program → Bool
  | .ordinary p => !helper && p.run.isSome
  | .trapped p => helper && p.run.isSome

def Passed (helper : Bool) : Program → Prop
  | .ordinary p => helper = false ∧ ∃ h i t b,
      Arrays.Forward.set branded Proxies.inert p.before arrayProto (indexKey 0)
        (.primitive (.text p.inherited)) = some (.normal (),h) ∧
      Spliced h p.args i t ∧ p.Flags t i b
  | .trapped p => helper = true ∧ ∃ h t,
      p.start = some h ∧ Spliced h [num 0] outer t ∧ p.Compared t

theorem Ordinary.started {p : Ordinary} {h : Memory} (ok : p.start = some h) :
    Arrays.Forward.set branded Proxies.inert p.before arrayProto (indexKey 0)
      (.primitive (.text p.inherited)) = some (.normal (),h) := by
  obtain ⟨⟨result,_⟩,done,rest⟩ := unpack ok
  cases result with
  | normal u => cases u;cases rest;exact done
  | _ => cases rest

theorem sound {p : Program} {helper : Bool} (ok : verify helper p = true) : Passed helper p := by
  cases p with
  | ordinary p =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok.2
    | some b =>
      obtain ⟨h,first,rest⟩ := unpack ran
      obtain ⟨⟨i,t⟩,method,flags⟩ := unpack rest
      exact ⟨ok.1,h,i,t,b,Ordinary.started first,cut_ok method,Ordinary.observed flags⟩
  | trapped p =>
    rw [verify,Bool.and_eq_true] at ok
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok.2
    | some b =>
      obtain ⟨h,start,rest⟩ := unpack ran
      obtain ⟨⟨i,t⟩,method,rest⟩ := unpack rest
      obtain ⟨_,id,rest⟩ := unpack rest
      obtain ⟨_,yes,_⟩ := unpack rest
      rw [of_decide_eq_true (guarded id)] at method
      exact ⟨ok.1,h,t,start,cut_ok method,Trapped.compared (guarded yes)⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end JsProof.Test262.ArraySpliceWrites
