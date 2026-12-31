import Test262SmTypedWrapRun

/-!
A strict or non-strict caller executes the three phases with foreign and local constructors, using the recovered inner Scripts only in the designated foreign realm.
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


open SmTypedClone (Each)
abbrev approved := checked

structure Runs (p : Program) : Prop where
  code : Checked p
  plain : Each .native (Donor p .plain)
  localDescriptor : Attributes.Saved
  localLoop : Each .native (Donor p .localTrap)
  exportAndDeclare : Globals.Bound
  foreignDescriptor : Attributes.Saved
  compiled : Evaluated p
  foreignLoop : Each .native (Donor p .foreignTrap)
  restored : Attributes.Cycle p.message

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    have valid := checked_iff.mp ok
    exact ⟨valid,phase valid _,Attributes.saved,phase valid _,Globals.bindings,
      Attributes.saved,evaluated valid,phase valid _,Attributes.cycle _⟩
  · intro valid
    exact checked_iff.mpr valid.code

theorem execution_counts {p} (_ : Runs p) :
    let n := (roster .native).length
    3*n*n = 300 ∧ 2*n+1+2*n*n = 221 ∧ 2*3*n*n = 600 :=
  ⟨rfl,rfl,rfl⟩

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

end JsProof.Test262.SmTypedWrap
