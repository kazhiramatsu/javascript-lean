import Test262SmTypedWrapRead
import Test262TypedArrayIndexRealmName

/-!
Recover and parse the expanded constructor invocation for every distinct concrete constructor name, separately from the descriptor inspection, poisoning and restoration fragments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWrap
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open SmGeneratorSyntax (rescan Recovered recovered)
open SmTypedClone (decode Accepted)
open TypedArrayIndexRealm (Bound bound)

def Program.input (p : Program) := decode p.items

-- An eval string must re-lex, satisfy the whole grammar, and have no
-- hidden tail. Missing text or invalid escapes do not count as a JS error.
def reads (s : Text) (test : Tokens → Bool) : Bool :=
  match rescan s with
  | some t => test t
  | none => false

def Read (s : Text) (test : Tokens → Bool) :=
  ∃ ts, rescan s = some ts ∧ Recovered s ts ∧ test ts = true

theorem reads_iff {s f} : reads s f = true ↔ Read s f := by
  unfold reads
  cases e : rescan s with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,eq,_⟩; rw [e] at eq; cases eq
  | some ts =>
    constructor
    · intro ok; exact ⟨ts,e,recovered e,ok⟩
    · rintro ⟨t,eq,_,read⟩
      rw [e] at eq
      cases eq
      exact read

def inRealm (p : Program) (e : Element) := reads (p.interpolated.code e)
  (fun ts => decide (literal e.name ts = some (p.items,[])))

structure Generated (p : Program) (e : Element) : Prop where
  viaName : Bound e
  executed : ∃ ts, rescan (p.interpolated.code e) = some ts ∧
    Recovered (p.interpolated.code e) ts ∧ literal e.name ts = some (p.items,[])

theorem inRealm_iff {p e} : inRealm p e = true ↔ Generated p e := by
  constructor
  · intro ok
    obtain ⟨ts,lexed,derived,expr⟩ := reads_iff.mp ok
    exact ⟨bound e,ts,lexed,derived,of_decide_eq_true expr⟩
  · intro ok
    obtain ⟨ts,lexed,derived,expr⟩ := ok.executed
    exact reads_iff.mpr ⟨ts,lexed,derived,decide_eq_true expr⟩

def checked (p : Program) : Bool :=
  SmTypedClone.accepts p.input &&
  (roster .native).all (fun c => inRealm p c.element) &&
  reads p.vars (fun t => decide (setup "var" t = some (p.message,[]))) &&
  reads p.replace (fun t => decide (define false t = some [])) &&
  reads p.restore (fun t => decide (define true t = some []))

structure Checked (p : Program) : Prop where
  numbers : Accepted p.input
  names : ∀ c ∈ roster .native, Generated p c.element
  vars : Read p.vars (fun t => decide (setup "var" t = some (p.message,[])))
  replace : Read p.replace (fun t => decide (define false t = some []))
  restore : Read p.restore (fun t => decide (define true t = some []))

theorem checked_iff {p} : checked p = true ↔ Checked p := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    SmTypedClone.accepts_iff,Values.checked_all,reads_iff,reads_iff,reads_iff]
  constructor
  · rintro ⟨⟨⟨⟨nums,names⟩,v⟩,r⟩,s⟩
    exact ⟨nums,fun c mem => inRealm_iff.mp (names c mem),v,r,s⟩
  · intro ok
    exact ⟨⟨⟨⟨ok.numbers,fun c mem => inRealm_iff.mpr (ok.names c mem)⟩,ok.vars⟩,ok.replace⟩,ok.restore⟩

end JsProof.Test262.SmTypedWrap
