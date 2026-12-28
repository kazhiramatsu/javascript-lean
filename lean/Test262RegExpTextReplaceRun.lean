import Test262RegExpTextReplaceCall

/-! Both string and callable replacements execute the full collection
and rendering paths, including groups, GetSubstitution and ToString. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextReplace
open Objects
open RegExpBorrowedText (Header Literal prepare Prepared Local local_binding)
open RegExpProtocol (Kind)
open RegExpSubstitution (applyCall Applied applied_iff)
open RegExpMatch (resolve Resolved resolved)
open StringScripts (World State)
open Values (Text)

structure Row where
  literal : Literal
  arg : Argument
  expected : Text
  deriving Lean.ToExpr

abbrev Program := RegExpBorrowedText.Script Row

def inspect (s : Text) : Outcome State Objects.Value → Option World
  | (.normal (.primitive (.text actual)),h) =>
    if Harness.same (.text actual) (.text s) then some h else none
  | _ => none

theorem observed (ok : inspect s out = some u) :
    ∃ result, out = (.normal (.primitive (.text result)),u) ∧
      Harness.same (.text result) (.text s) = true := by
  unfold inspect at ok
  split at ok
  next actual h =>
    split at ok
    next same => cases ok;exact ⟨actual,rfl,same⟩
    next => cases ok
  next => cases ok

def step (f : Header) (h : World) (r : Row) : Option World := do
  let (x,t) ← prepare f h r.literal
  let (ops,v,w) := load x t r.arg
  if f.extra.isSome && resolve w Kind.replace.loan then
    let out ← applyCall ops w x.self f.input v
    inspect r.expected out
  else none

def Step (f : Header) (h : World) (r : Row) (u : World) :=
  ∃ x t ops v w formal result, Prepared f h r.literal x t ∧ Loaded x t r.arg ops v w ∧
    f.extra = some formal ∧ Local formal v ∧ Resolved w Kind.replace.loan ∧
    Applied ops w x.self f.input v (.normal (.primitive (.text result)),u) ∧
    Harness.same (.text result) (.text r.expected) = true

theorem stepped : RegExpBorrowedText.Sound step Step := by
  intro f h r u ok
  obtain ⟨⟨x,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
  have arg := loaded x t r.arg
  dsimp only at rest arg
  generalize load x t r.arg = setup at rest arg
  obtain ⟨ops,v,w⟩ := setup
  dsimp only at rest arg
  split at rest
  next yes =>
    obtain ⟨valid,found⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨out,called,done⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨result,rfl,same⟩ := observed done
    cases req : f.extra with
    | none => rw [req] at valid;cases valid
    | some formal =>
      exact ⟨x,t,ops,v,w,formal,result,RegExpBorrowedText.prepared ready,arg,req,
        local_binding _ _,resolved found,applied_iff.mp called,same⟩
  next => cases rest

def check := RegExpBorrowedText.check step
def Verified := RegExpBorrowedText.Verified Step

theorem verified (ok : check p = true) : Verified p := RegExpBorrowedText.verified stepped ok

end JsProof.Test262.RegExpTextReplace
