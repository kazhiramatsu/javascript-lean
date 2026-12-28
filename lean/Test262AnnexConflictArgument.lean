import Test262AnnexConflictObservation

/-!
Reusable eval call parsing for readers over restricted inner grammars. The literal chunks are concatenated as UTF-16 code units before scanning and any unconsumed token is fatal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (unpack repack)
open AnnexEval (concat Reader)
open ScopeEval.Inner (code)

variable {A : Type}

def rescan (text : Text) : Option Tokens := do
  guard (text.all (fun n => n < 128))
  guard ((code text).map Char.toNat = text)
  Runtime.Lex.scan false (text.length+1) false (code text)

def Recovered (text : Text) (ts : Tokens) :=
  text.all (fun n => n < 128) = true ∧ (code text).map Char.toNat = text ∧
    Runtime.Lex.Scanned false false (code text) ts

theorem rescan_sound {text ts} (ok : rescan text = some ts) : Recovered text ts := by
  obtain ⟨_,a,ok⟩ := unpack ok
  obtain ⟨_,b,ok⟩ := unpack ok
  exact ⟨ScopeEval.allowed a,ScopeEval.allowed b,Runtime.Lex.scan_sound ok⟩

def textArgument (r : Reader A) (chunks : List Text) : Option A := do
  let ts ← rescan (concat chunks)
  let (q,[]) ← r ts | none
  pure q

def Decoded (r : Reader A) (chunks : List Text) (p : A) : Prop :=
  ∃ ts, Recovered (concat chunks) ts ∧ r ts = some (p,[])

theorem text_sound {r : Reader A} {chunks p}
    (ok : textArgument r chunks = some p) : Decoded r chunks p := by
  obtain ⟨_,first,rest⟩ := unpack ok
  obtain ⟨⟨a,tail⟩,read,eq⟩ := unpack rest
  cases tail <;> cases eq
  exact ⟨_,rescan_sound first,read⟩

def wrapper : Reader (List Text) := fun more => do
  let t ← AsyncFromSync.take [.lp,.word "function",.lp,.rp,.lc] more
  let (arg,t) ← AnnexEval.actual t
  pure (arg,← AsyncFromSync.take [.rc,.lp,.rp,.rp,.semi] t)

end JsProof.Test262.AnnexConflict
