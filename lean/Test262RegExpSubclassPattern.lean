import ObjectRegExpGlobalNamed
import Test262RegExpNameCompile
import Test262RegExpModifierPattern

/-! Patterns passed as String arguments to a derived RegExp constructor.
Flags are checked for duplicates before use. The named grammar and
numbering pass share one traversal. Also admit a single ordered ASCII
range as the entire pattern. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Objects
open Objects.RegExpContext (Term)
open Values (Text)

def alpha (v : Nat) : Bool := (65 ≤ v && v ≤ 90) || (97 ≤ v && v ≤ 122)

def body : Text → Option (Term × RegExpNames.Names)
  | [91,a,45,b,93] =>
    if alpha a && alpha b && a ≤ b then
      some (RegExpNameGrammar.classAtom (.range a b) false,[])
    else none
  | s => do
    let (p,ns,[]) ← RegExpNameGrammar.expression s.length (.basic .empty) [] s | none
    return (p,ns)

def compile (s f : Text) : Option RegExpGlobalNamed.Program := do
  let chars ← RegExpFault.ascii s
  let flags ← RegExpFault.ascii f
  let (p,ns) ← body s
  if RegExpModifier.admits chars flags && flags.contains 'g' &&
      decide (p.upper ≤ ns.length ∧ ns.length = p.slots.length ∧ ns.length ≤ 128) then
    return ⟨p,ns,flags.contains 'y',RegExpContext.Syntax.modes flags⟩
  none

structure Decoded (s f : Text) (p : RegExpGlobalNamed.Program) : Prop where
  parsed : body s = some (p.body,p.names)
  syntaxFlags : ∃ chars flags, RegExpFault.ascii s = some chars ∧
    RegExpFault.ascii f = some flags ∧ RegExpModifier.admits chars flags = true ∧
    flags.contains 'g' = true ∧ p.sticky = flags.contains 'y' ∧
    p.modes = RegExpContext.Syntax.modes flags
  ordered : p.body.upper ≤ p.names.length ∧ p.names.length = p.body.slots.length
  bounded : p.names.length ≤ 128

theorem decoded (ok : compile s f = some p) : Decoded s f p := by
  obtain ⟨cs,a,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fs,b,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨_,_⟩,parsed,last⟩ := Assign.bind_some_iff.mp rest
  dsimp only at last
  split at last
  next guardOk =>
    cases last
    obtain ⟨first,good⟩ := Bool.and_eq_true_iff.mp guardOk
    obtain ⟨admit,global⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨upper,num,small⟩ := of_decide_eq_true good
    exact ⟨parsed,⟨cs,fs,a,b,admit,global,rfl,rfl⟩,⟨upper,num⟩,small⟩
  next => cases last

end JsProof.Test262.RegExpSubclass
