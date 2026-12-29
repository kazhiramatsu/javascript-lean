import Test262ArrayReserveRead
import Test262ArrayReserveStep

/-!
The initializer runs once. Subsequent calls are linked by real Set steps
on the allocated array-like object and include all earlier exceptions in
the heap. Only the implementation-approximated powers are conditional.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayReserve
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish nat)
open Assignments (ascii)
open Assign (lengthKey)
open ArraySearch (truncate toLength limit)
open ArraySpecies (ctorKey speciesKey)
open Reservation (Fault)
set_option exponentiation.threshold 4096

def loop (h : Memory) : List Call → Option Memory
  | [] => some h
  | c::rest => do
    let n ← c.length.resolve
    let u ← assign h n
    let v ← step n c u
    loop v rest

inductive Later : Memory → List Call → Memory → Prop where
  | nil : Later h [] h
  | next : c.length.Yields n → h.extra.form = .guarded →
      Set invoke h src lengthKey (numeric n) (.object src) h.nodes.length (.normal true,u) →
      Performed n c u v → Later v rest t → Later h (c::rest) t

theorem later {h t : Memory} {cs : List Call} (ok : loop h cs = some t) : Later h cs t := by
  induction cs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,size,rest⟩ := unpack ok
    obtain ⟨_,put,rest⟩ := unpack rest
    obtain ⟨_,ran,more⟩ := unpack rest
    exact .next (Size.yields size) (assigned put).1 (assigned put).2 (performed ran) (ih more)

def execute (p : Script) : Option Memory := do
  let n ← p.first.length.resolve
  let h ← step n p.first (realm p.form p.before n)
  let t ← loop h p.changes
  guard (decide (t.extra.counts = p.final))
  return t

def verify (p : Script) := (execute p).isSome

def Passed (p : Script) : Prop :=
  ∃ n h t, p.first.length.Yields n ∧
    Performed n p.first (realm p.form p.before n) h ∧
    Later h p.changes t ∧ t.extra.counts = p.final

theorem sound {p : Script} (ok : verify p = true) : Passed p := by
  cases done : execute p with
  | none => rw [verify,done] at ok;cases ok
  | some z =>
    obtain ⟨n,size,rest⟩ := unpack done
    obtain ⟨h,first,rest⟩ := unpack rest
    obtain ⟨t,more,rest⟩ := unpack rest
    obtain ⟨_,final,_⟩ := unpack rest
    exact ⟨n,h,t,Size.yields size,performed first,later more,of_decide_eq_true (guarded final)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Script}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayReserve
