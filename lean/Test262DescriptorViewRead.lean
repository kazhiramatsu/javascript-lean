import Test262DescriptorViewKeys

/-! Closed descriptor scripts must actually use a projected reference.
Literals keep their values. A generated reference cannot alias a
source identifier or be invoked as a user function. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorView
open DescriptorScripts (Statement Action Store declared Sequence)
abbrev lexAll := SearchScripts.lexAll

def internalName (s : String) := decide ((bytes s).head? = some '#')

def projectedTerm : Term → Bool
  | .name x | .instance x => internalName x
  | .field b _ v => projectedTerm b || projectedTerm v
  | .member b _ => projectedTerm b
  | .apply _ x y z => projectedTerm x || projectedTerm y || projectedTerm z
  | .negative v | .typeOf v => projectedTerm v
  | .logicalAnd x y | .equal _ x y => projectedTerm x || projectedTerm y
  | _ => false

def action : Action → Bool
  | .write b _ v => projectedTerm b || projectedTerm v
  | .delete b _ => projectedTerm b
  | .evaluate v => projectedTerm v

def used : Statement → Bool
  | .declare _ (some v) | .assign _ v | .check v => projectedTerm v
  | .act a | .invocation _ _ _ a | .caught _ a => action a
  | .same _ x y => projectedTerm x || projectedTerm y
  | _ => false

def safe (p : List Statement) := p.any used && p.all (allowed (scope p))

def parse (tokens : Lex.Tokens) : Option (List Statement) := do
  guard (DescriptorScripts.contiguous tokens)
  let p ← sequence tokens.length (tokens.map Lex.Token.kind)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧ p.any used = true ∧
      p.all (allowed (scope p)) = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  exact ⟨boundary,Bool.and_eq_true_iff.mp valid⟩

def initial (p : List Statement) : Store := p.foldl declared realm
def accepts (strict helper : Bool) (p : List Statement) :=
  (DescriptorScripts.run strict helper (initial p) p).isSome

def obligation (p : List Statement) := p.any DescriptorScripts.observes

def Completes (strict helper : Bool) (p : List Statement) :=
  safe p = true ∧ obligation p = true ∧ ∃ t, Sequence strict helper (initial p) p t

theorem accepts_iff : accepts strict helper p = true ↔
    ∃ t, Sequence strict helper (initial p) p t := by
  unfold accepts
  constructor
  · intro yes
    cases hit : DescriptorScripts.run strict helper (initial p) p with
    | none => rw [hit] at yes;cases yes
    | some t => exact ⟨t,DescriptorScripts.run_iff.mp hit⟩
  · rintro ⟨t,ran⟩
    rw [DescriptorScripts.run_iff.mpr ran]
    rfl

end JsProof.Test262.DescriptorView
