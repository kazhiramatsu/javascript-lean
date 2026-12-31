import Test262SmTypedPoisonBufferRun

/-!
Retain every getter message, both wrapper kinds and the last successful expression value. The loop concludes with the final shared Float16Array as the Script completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoisonBuffer
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell view)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)
open SmTypedSet (config live bytesOf)
open FunctionNew (Store deny)
open TypedArrayIndex (Classified fetch)
open Values (Text)
open GeneratorMeta (fn hidden ascii)


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Program where
  size : Nat
  message : Text
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "var",.word "ctor",.word "of",
    .word "anyTypedArrayConstructors",.rp,.lc,.word "var",.word "testArray",.eq,
    .word "new",.word "ctor",.lp] ts
  let (n,t) ← AsyncFromSync.numberToken t
  let t ← take [.rp,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "testArray",
    .comma,.str (ascii "buffer"),.comma,.lc,.word "get"] t
  let (m,t) ← SmTypedClone.bodyError t
  let [] ← take [.rc,.rp,.semi,.word "testArray",.dot,.word "sort",.lp,.rp,.semi,.rc] t | none
  pure ⟨n,m⟩

def approved (p : Program) :=
  decide (0 < p.size ∧ p.size ≤ 1024) && SmTypedOffset.widths p.size

def last : Ctor := ⟨.float16,true⟩

def step (p : Program) (c : Ctor) (_ : Option Ctor) (out : Option Ctor) :=
  SmTypedShell.Bound c ∧ Row p.size p.message c ∧ out = some c

theorem sequence (all : Each .any (Row p.size p.message)) :
    SmTypedShell.Loop .any (step p) none (some last) := by
  suffices ∀ xs : List Ctor, (∀ c ∈ xs, c ∈ roster .any) → ∀ old,
      SmTypedLoop.Visits (step p) xs old (xs.foldl (fun _ c => some c) old) from
    SmTypedShell.loop_iff.mpr (this (roster .any) (fun _ h => h) none)
  intro xs
  induction xs with
  | nil => intro _ _;exact .done
  | cons c cs ih =>
    intro members old
    exact .more ⟨SmTypedShell.bound _,each_iff.mp all _ (members _ (.head _)),rfl⟩
      (ih (fun x h => members _ (.tail _ h)) (some c))

structure Runs (p : Program) : Prop where
  domain : 0 < p.size ∧ p.size ≤ 1024
  slots : ∀ e, Fits e p.size
  each : Each .any (Row p.size p.message)
  completed : SmTypedShell.Loop .any (step p) none (some last)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,SmTypedOffset.widths_iff]
  constructor
  · rintro ⟨size,fit⟩
    have each : Each .any (Row p.size p.message) :=
      each_iff.mpr (fun _ h => row h size.2 (fit _) p.message)
    exact ⟨size,fit,each,sequence each⟩
  · intro h;exact ⟨h.domain,h.slots⟩

theorem Runs.finalReceiver (ok : Runs p) (le : Bool) :
    ∃ t, TypedSort.Completes (view last.element p.size) le .omitted
      (blank p.size) (blank p.size) [] t (.normal target) := by
  have member : last ∈ roster .any := by decide
  obtain ⟨t,done,_⟩ := (each_iff.mp ok.each last member).returns le
  exact ⟨t,done.1⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedPoisonBuffer
