import Test262ThisNest
import Test262DynamicFunctionCreate
import Test262AnnexConflictArgument

/-!
Dynamic function construction and eval consume the entire inner UTF-16 string. The ordinary Function constructor and new Function use the same intrinsic prototype when called with the pristine builtin. The host is assumed to permit string compilation in this audited realm. The accepted parameter source is empty. Backslash escapes within the already decoded inner program are excluded to preserve exact directive spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisDynamic
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame Site Reader)
open ThisNest (bare classified)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

open AsyncFromSync (take start)

inductive Origin where
  | direct
  | alias
  | maker (construct : Bool)
  deriving Lean.ToExpr

def form (construct : Bool) : DynamicFunction.Form :=
  if construct then .construct else .call

def argument (text : Text) : DynamicFunction.Argument :=
  ⟨.constant (.primitive (.literal (.text text))),[]⟩

/-- No argument coercion can invoke user code. There is one textual
body and the empty parameter source. -/
theorem prepared (s : DynamicFunction.Trace) (text : Text) :
    Objects.DynamicFunction.Prepared DynamicFunction.argument DynamicFunction.toText s
      [argument text] (.ok ⟨[],text⟩,s) :=
  Objects.DynamicFunction.prepare_iff.mp rfl

theorem intrinsic (construct : Bool) :
    FunctionInstance.resolves DynamicFunction.base (DynamicFunction.target (form construct))
      DescriptorScripts.prototypeKey FunctionGate.proto = some DynamicFunction.base := by
  cases construct <;> rfl

inductive Query where
  | self | tag | invoke
  deriving Lean.ToExpr, DecidableEq

structure Code where
  force : Bool
  query : Query
  deriving Lean.ToExpr

def term : Reader Query
  | ⟨.word "this",_⟩::t => some (.self,t)
  | ⟨.word "typeof",_⟩::t => do pure (.tag,← take [.word "this"] t)
  | ⟨.word "f",_⟩::t => do pure (.invoke,← take [.lp,.rp] t)
  | _ => none

def body (origin : Origin) : Reader Code := fun ts => do
  let (force,t) ← ThisForward.directive ts
  let t ← match origin with
    | .maker _ => start "return" t
    | _ => some t
  let (q,t) ← term t
  let rest := match t with | ⟨.semi,_⟩::tail => tail | _ => t
  pure (⟨force,q⟩,rest)

structure Source where
  origin : Origin
  text : Text
  deriving Lean.ToExpr

def compile (s : Source) : Option Code :=
  if s.text.contains 92 then none else AnnexConflict.textArgument (body s.origin) [s.text]

def Compiled (s : Source) (code : Code) :=
  s.text.contains 92 = false ∧ ∃ ts,
    AnnexConflict.rescan (AnnexEval.concat [s.text]) = some ts ∧ body s.origin ts = some (code,[])

theorem compiled_iff : compile s = some code ↔ Compiled s code := by
  constructor
  · intro ok
    unfold compile at ok
    split at ok
    next => cases ok
    next no =>
      obtain ⟨ts,scan,ok⟩ := unpack ok
      obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
      cases tail <;> cases done
      exact ⟨Bool.eq_false_iff.mpr no,ts,scan,read⟩
  · rintro ⟨raw,ts,lex,read⟩
    rw [compile,raw]
    exact repack lex (repack read rfl)

theorem Compiled.recovered (ok : Compiled s code) :
    AnnexConflict.Decoded (body s.origin) [s.text] code := by
  obtain ⟨_,ts,scan,read⟩ := ok
  exact ⟨ts,AnnexConflict.rescan_sound scan,read⟩

end JsProof.Test262.ThisDynamic
