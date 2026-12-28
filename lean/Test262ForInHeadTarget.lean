import Test262ForInHeadInput
import Test262ForOfAssignObject

/-!
Every counted source contains exactly one enumerable key. The
second character of a key in a repeated var pattern overwrites the
first. A declaration without an initializer performs no further write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Values (Text)
open ForOf.Lexical (Atom Memory Answer globals load num destructured readVar)
open GeneratorMeta (ascii str)
open ForInScope (characters text)
open ForOf.Lexical (atValue)

inductive Target where
  | declared | bare | grouped | member | variable | again | letName | twice
  deriving Lean.ToExpr

def outer (values : List Atom) : Option Answer := do
  let start : Memory := { outside := .initialized .undef }
  let now := values.foldl Memory.outerWrite start
  load now globals

def lexical (v : Atom) :=
  let h : Memory := {outside := .tdz}
  load (h.bind false v) (h.fresh [] false)

def assign : Target → Text → Option Answer
  | .declared,k => lexical (text k)
  | .bare,k | .grouped,k | .variable,k | .again,k | .letName,k => outer [text k]
  | .member,k => (ForOf.Target.fieldWrite none (GeneratorMeta.key "y") (text k)).map Answer.normal
  | .twice,k =>
    let xs := characters k
    outer [atValue xs 0,atValue xs 1]

def actual : Target → Text → Atom
  | .twice,k => atValue (characters k) 1
  | _,k => text k

theorem binding (lhs : Target) (k : Text) : assign lhs k = some (.normal (actual lhs k)) := by
  cases lhs with
  | member =>
    rw [assign,ForOf.Target.field_exact]
    rfl
  | _ => rfl

def counted (lhs : Target) (subject : Subject) : Option (List Answer) := do
  let .keys ks ← acquire subject | none
  let [k] := ks | none
  let result ← assign lhs k
  pure [result,.normal (num ks.length)]

theorem one_visit {subject k} (ok : acquire subject = some (.keys [k])) (lhs : Target) :
    counted lhs subject = some [.normal (actual lhs k),.normal (num 1)] :=
  Objects.Assign.bind_some_iff.mpr ⟨_,ok,
    Objects.Assign.bind_some_iff.mpr ⟨_,binding lhs k,rfl⟩⟩

theorem last_write (k : Text) (v : Atom) :
    counted .twice (.literal k v) =
      some [.normal (atValue (characters k) 1),.normal (num 1)] :=
  one_visit (literal k v) .twice

theorem grouped (subject : Subject) : counted .grouped subject = counted .bare subject := by
  unfold counted
  cases acquire subject with
  | none => rfl
  | some e =>
    cases e with
    | stop => rfl
    | keys ks =>
      cases ks with
      | nil => rfl
      | cons k ks => cases ks <;> rfl

def pattern : Option (List Answer) := do
  let .keys [k] ← acquire .created | none
  destructured (atValue (characters k) 0)

theorem first_only :
    pattern = some [.normal ForOf.Lexical.undefinedText,.normal (str "k")] := rfl

end JsProof.Test262.ForInHead
