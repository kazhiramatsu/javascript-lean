import Test262SmSuperSyntaxRead

/-!
Direct eval in a lexical arrow at Script level has no derived constructor environment. The same source inside a derived constructor can perform SuperCall.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


open SmClassEval (Layer Parsed thisEnvironment decode)

-- ParseText and the caller-sensitive restrictions of PerformEval are
-- separate checks. Only proven Contains in a context with no derived
-- constructor can contribute this syntax error.
def reject (chain : List Layer) (s : Text) : Option (EvalResult.Decoded Form) := do
  let e ← decode s
  guard ((thisEnvironment chain).isNone && contains e)
  pure .syntaxError

def engine (chain : List Layer) : EvalResult.Engine Form World :=
  ⟨reject chain,fun _ _ _ _ => none⟩

def site : List Layer := [.arrow]

theorem absence : thisEnvironment site = none := rfl

theorem reject_iff {chain s} :
    reject chain s = some .syntaxError ↔
      thisEnvironment chain = none ∧ ∃ e, Parsed s e ∧ Contains e := by
  unfold reject
  constructor
  · intro ok
    obtain ⟨e,read,yes⟩ := unpack ok
    obtain ⟨_,valid,_⟩ := unpack yes
    have hit := guarded valid
    obtain ⟨noneHere,found⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨Option.isNone_iff_eq_none.mp noneHere,e,SmClassEval.decode_iff.mp read,contains_iff.mp found⟩
  · rintro ⟨missing,e,read,found⟩
    refine repack (SmClassEval.decode_iff.mpr read) ?_
    rw [missing,contains_iff.mpr found]
    rfl

abbrev argument (s : Text) : V := .primitive (.text s)

def call (strict : Bool) (s : Text) (h : World) :=
  EvalResult.perform (engine site) true ⟨strict,true⟩ (argument s) h

theorem onlyError {s d} (hit : reject site s = some d) : d = .syntaxError := by
  unfold reject at hit
  obtain ⟨_,_,ok⟩ := unpack hit
  obtain ⟨_,_,ret⟩ := unpack ok
  cases ret; rfl

theorem call_iff {strict s h c t} :
    call strict s h = some (c,t) ↔
      (∃ e, Parsed s e ∧ Contains e) ∧ c = .syntaxError ∧ t = h := by
  constructor
  · intro ok
    cases EvalResult.perform_iff.mp ok with
    | identity fail => cases fail
    | invalid text _ hit =>
      change some s = some _ at text; cases text
      exact ⟨(reject_iff.mp hit).2,rfl,rfl⟩
    | empty _ _ read => cases onlyError read
    | complete _ _ read => cases onlyError read
  · rintro ⟨found,rfl,rfl⟩
    exact EvalResult.perform_iff.mpr (.invalid (text:=s) rfl rfl (reject_iff.mpr ⟨absence,found⟩))

theorem disabled (strict s h) :
    EvalResult.perform (engine site) false ⟨strict,true⟩ (argument s) h = none := rfl

theorem derived {s e} (read : Parsed s e) (found : Contains e)
    (id : Nat) (a : SmClassEval.Activation) :
    reject [.arrow,.constructor id] s = none ∧
    ∃ n l, (l = .superCall ∨ l = .superThenRead) ∧ SmClassEval.Direct n s l a := by
  obtain ⟨n,l,path,yes⟩ := found.route
  exact ⟨by unfold reject;rw [SmClassEval.decode_iff.mpr read];rfl,
    n,l,yes,(SmClassEval.Path.direct read path).direct_call a⟩

end JsProof.Test262.SmSuperSyntax
