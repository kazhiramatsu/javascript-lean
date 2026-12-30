import Test262RegExpPairKeysEvaluation

/-! An assertion may place its pair literal on either side. The
allocation and method-call order follows the source, including for an
inline RegExp literal. The global undefined is read before the field. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpPairKeys
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpGroupView (child Child accessed range checkArray ComparedTo compared)
open RegExpReferences (agrees Agrees agreement)
open RegExpIndexView (absentName)
open RegExpExecArguments (read Saw saw)

inductive Expect where
  | literalFirst (name : Text) (a b : Nat)
  | literalLast (name : Text) (a b : Nat)
  | missing (name : Text)
  deriving Lean.ToExpr

def inspect (base : Base) (h : World) : Expect → Option World
  | .literalFirst name a b => do
    let (i,u) ← RegExpReferences.left h (.literal (range a b))
    let (g,t) ← property u base
    let j ← child t g (.string name)
    guard (agrees t j i)
    return t
  | .literalLast name a b => do
    let (g,u) ← property h base
    let j ← child u g (.string name)
    checkArray u j (range a b)
  | .missing name => do
    guard (absentName.check h)
    let (g,t) ← property h base
    guard (read t g (.string name) .undef)
    return t

inductive Inspected (base : Base) (h : World) : Expect → World → Prop where
  | literalFirst : RegExpReferences.Left h (.literal (range a b)) i u →
      Property u base g t → Child t g (.string name) j → Agrees t j i →
      Inspected base h (.literalFirst name a b) t
  | literalLast : Property h base g u → Child u g (.string name) j → ComparedTo u j (range a b) t →
      Inspected base h (.literalLast name a b) t
  | missing : absentName.Read h → Property h base g t → Saw t g (.string name) .undef →
      Inspected base h (.missing name) t

theorem inspected (ok : inspect base h q = some t) : Inspected base h q t := by
  cases q with
  | literalFirst name a b =>
    rw [inspect] at ok
    cases made : RegExpReferences.left h (.literal (range a b)) with
    | none => rw [made] at ok;cases ok
    | some z =>
      obtain ⟨i,u⟩ := z
      rw [made] at ok
      obtain ⟨_,init,more⟩ := Assign.bind_some_iff.mp ok
      cases init
      obtain ⟨⟨g,w⟩,group,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨j,field,more⟩ := Assign.bind_some_iff.mp more
      obtain ⟨_,yes,last⟩ := Assign.bind_some_iff.mp more
      cases last
      exact .literalFirst (RegExpReferences.left_done made) (property_ok group)
        (accessed field) (agreement (GeneratorMeta.guarded yes))
  | literalLast =>
    obtain ⟨⟨g,u⟩,group,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨j,field,done⟩ := Assign.bind_some_iff.mp more
    exact .literalLast (property_ok group) (accessed field) (compared done)
  | missing =>
    obtain ⟨_,global,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨g,w⟩,group,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact .missing (RegExpMatch.Lookup.read (GeneratorMeta.guarded global))
      (property_ok group) (saw (GeneratorMeta.guarded yes))

end JsProof.Test262.RegExpPairKeys
