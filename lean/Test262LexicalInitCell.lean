import Test262ForOfScopeCell

/-!
A one-name declarative environment projection. Lookup yields an address even during the temporal dead zone. Store versions are persistent and only the newest entry for a given address is visible. Each runtime allocation supplies a fresh address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalInit
open ForOf.Lexical (Slot Atom)
open AsyncNamedScope (Environment get)

abbrev Site := Nat
abbrev Chain := Environment Site

structure Binding where
  fixed : Bool
  slot : Slot
  deriving DecidableEq

abbrev Store := List (Site × Binding)

def lookup (site : Site) : Store → Option Binding
  | [] => none
  | (address,cell) :: rest => if address = site then some cell else lookup site rest

def reserve (site : Site) (fixed : Bool) (s : Store) : Store := (site,⟨fixed,.tdz⟩) :: s

def initialized (site : Site) (fixed : Bool) (v : Atom) (s : Store) : Store :=
  (site,⟨fixed,.initialized v⟩) :: s

def install (site : Site) (v : Atom) (s : Store) : Option Store := do
  let ⟨fixed,.tdz⟩ ← lookup site s | none
  pure (initialized site fixed v s)

theorem own (site fixed v s) :
    lookup site (initialized site fixed v s) = some ⟨fixed,.initialized v⟩ := by
  rw [initialized,lookup,ite_eq_left rfl]

theorem reserved (site fixed s) : lookup site (reserve site fixed s) = some ⟨fixed,.tdz⟩ := by
  rw [reserve,lookup,ite_eq_left rfl]

theorem other {i j} (different : i ≠ j) (b : Binding) (s : Store) :
    lookup i ((j,b) :: s) = lookup i s := by
  rw [lookup,ite_eq_right (Ne.symm different)]

theorem once (site fixed v w s) :
    let before := reserve site fixed s
    let after := initialized site fixed v before
    install site v before = some after ∧ install site w after = none := by
  dsimp only
  rw [install,reserved,install,own]
  exact ⟨rfl,rfl⟩

def bind (site : Site) (fixed : Bool) (parent : Chain) : Chain :=
  some ⟨site,!fixed,fixed⟩ :: parent

/-- Additional execution contexts have no declaration of this name. -/
def through : Nat → Chain → Chain
  | 0,env => env
  | depth+1,env => none :: through depth env

theorem empty_contexts (depth : Nat) (env : Chain) : get (through depth env) = get env := by
  induction depth with
  | zero => rfl
  | succ _ ih => exact ih

theorem found (depth site fixed parent) :
    get (through depth (bind site fixed parent)) = some site := by
  rw [empty_contexts];rfl

theorem shadow (depth site fixed parent) (otherSite : Site) (mode : Bool) :
    get (through depth (bind site fixed (bind otherSite mode parent))) = some site :=
  found ..

end JsProof.Test262.LexicalInit
