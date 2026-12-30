import Test262StringPatternCallbackFunction

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.StringPatternCallback
open Objects
open Values (Text)
open StringScripts (World)
open RegExpProtocol (Instance)
open StringPatternReplace

structure Program where
  declaration : Declaration
  subject : Text
  regexp : Source
  expected : Text
  deriving Lean.ToExpr

def library (r : Instance) (d : Declaration) := extend (StringPattern.matchesOps r) d

def execute (p : Program) : Option World := do
  guard (StringPattern.charRange p.subject && p.subject.length ≤ 192)
  let h ← install p.declaration
  let (r,t) ← prepare h p.regexp
  let u ← locate p.subject t
  guard ((binding p.declaration).check u)
  let (s,w) ← invoke (library r p.declaration) r u p.subject (.object fn)
  guard (decide (s = p.expected))
  return w

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ h r t u w, Installed p.declaration h ∧ Prepared h p.regexp r t ∧
    Located p.subject t u ∧ (binding p.declaration).Read u ∧
    Invoked (library r p.declaration) r u p.subject (.object fn) p.expected w

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases res : execute p with
  | none => rw [res] at ok;cases ok
  | some w =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp res
    obtain ⟨_,allocated,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,_⟩,created,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,reference,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨s,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,same,_⟩ := Assign.bind_some_iff.mp rest
    have eq : s = p.expected := of_decide_eq_true (GeneratorMeta.guarded same)
    subst s
    exact ⟨_,_,_,_,_,installed allocated,prepared created,located found,
      RegExpMatch.Lookup.read (GeneratorMeta.guarded reference),invoked ran⟩

end JsProof.Test262.StringPatternCallback
