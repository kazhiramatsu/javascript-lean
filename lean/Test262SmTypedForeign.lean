import Test262SmTypedForeignRows

/-!
Two indirect eval Scripts in the factory realm. Both inhabit the same typed-copy route in the caller. The profile requires both SharedArrayBuffer intrinsics and a fresh realm supporting string compilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedForeign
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
open SmTypedClone (assertProto assertBuffer bodyError nativeLoop)

def Foreign (k : Kind) (s : Text) : Prop :=
  ∃ ts, rescan s = some ts ∧ Recovered s ts ∧ take k.expression ts = some [] ∧
    ∀ le, ∃ mem, TypedCtorNew.Made k.source .int32 .passthrough le mem

theorem accepts_iff {k s} : accepts k s = true ↔ Foreign k s := by
  unfold accepts
  cases e : rescan s with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,eq,_⟩; rw [e] at eq; cases eq
  | some ts =>
    constructor
    · intro ok; exact ⟨ts,e,recovered e,of_decide_eq_true ok,initialized k⟩
    · rintro ⟨t,eq,_,read,_⟩
      rw [e] at eq
      cases eq
      exact decide_eq_true read

structure Runs (p : Program) : Prop where
  standard : Foreign .direct p.standard
  shared : Foreign .shared p.shared
  created : ∃ t, Buffers.Build.Created Buffers.Build.bounded sharedRequest
      (.ok ⟨16,4,.shared 0 none⟩,t)
  list : Outer
  executed : Traversal (fun k => ∃ t, Row k p.message t)

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨accepts_iff.mp a,accepts_iff.mp b,shared_buffer,outer,traverse (fun k => row k _)⟩
  · intro run
    exact Bool.and_eq_true_iff.mpr ⟨accepts_iff.mpr run.standard,accepts_iff.mpr run.shared⟩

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

end JsProof.Test262.SmTypedForeign
