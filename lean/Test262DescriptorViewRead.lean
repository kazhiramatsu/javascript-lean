import Test262DescriptorViewKeys

/-! Closed descriptor scripts must actually use a projected reference.
Literals keep their values. A generated reference cannot alias a
source identifier or be invoked as a user function. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorView
open DescriptorScripts (Statement Action Store declared Sequence)
abbrev lexAll := SearchScripts.lexAll

def internalName (s : String) := decide ((bytes s).head? = some '#')

def mentions (f : String → Bool) : Term → Bool
  | .name x | .instance x => f x
  | .field b _ v => mentions f b || mentions f v
  | .member b _ => mentions f b
  | .apply _ x y z => mentions f x || mentions f y || mentions f z
  | .negative v | .typeOf v => mentions f v
  | .logicalAnd x y | .equal _ x y => mentions f x || mentions f y
  | _ => false

def action (f : String → Bool) : Action → Bool
  | .write b _ v => mentions f b || mentions f v
  | .delete b _ => mentions f b
  | .evaluate v => mentions f v

def uses (f : String → Bool) : Statement → Bool
  | .declare _ (some v) | .assign _ v | .check v => mentions f v
  | .act a | .invocation _ _ _ a | .caught _ a => action f a
  | .same _ x y => mentions f x || mentions f y
  | .deleteTest b .. => mentions f b
  | .verify b _ v _ => mentions f b || mentions f v
  | .probe _ b _ v _ => mentions f b || mentions f v
  | _ => false

def used := uses internalName

-- Direct Script this cannot meet an added root accessor. Otherwise a
-- callback could observe a global binding omitted from the projection.
def isolated (p : List Statement) :=
  !(p.any (uses (· == "#this")) && p.any (uses (· == Family.object.target)))

def safe (p : List Statement) :=
  isolated p && p.any used && p.all (allowed (scope p))

def parse (tokens : Lex.Tokens) : Option (List Statement) := do
  guard (DescriptorScripts.contiguous tokens)
  let p ← sequence tokens.length (tokens.map Lex.Token.kind)
  guard (safe p)
  return p

theorem accepted_scope (ok : parse tokens = some p) :
    DescriptorScripts.contiguous tokens = true ∧ isolated p = true ∧ p.any used = true ∧
      p.all (allowed (scope p)) = true := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨_,_,last⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨valid,done⟩ := DescriptorScripts.guard_then.mp last
  cases done
  obtain ⟨both,steps⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨root,names⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨boundary,root,names,steps⟩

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
