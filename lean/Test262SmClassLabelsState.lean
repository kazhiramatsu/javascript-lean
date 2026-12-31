import Test262SmClassLabelsSyntax

/-!
Preserve the identity and constant result of each static name accessor in a method table. Ordinary class installation determines the real own descriptor after every step. Computed names require the exact previously read prop declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassLabels
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)
open SmClassMembers (Closure)


abbrev Env (α : Type) := List (String × α)
abbrev Bodies := List (Nat × Member)

def lookup (label : String) : Env Nat → Option Nat
  | [] => none
  | (k,i)::xs => if label = k then some i else lookup label xs

def find (i : Nat) : Bodies → Option Member
  | [] => none
  | (j,m)::xs => if i = j then some m else find i xs

structure World where
  heap : Store
  labels : Env Nat := []
  bodies : Bodies := []
  helper : Bool := false
  tmp : Option Nat := none

-- Hoist testName (first default at index 5) and the verified key helper.
def initial : World :=
  {heap := (FunctionNew.ordinary (FunctionNew.ordinary FunctionNew.start "testName" 5).2 "prop" 0).2}

def Member.metadata (m : Member) : Entry :=
  ⟨true,match m with
    | .getter .. => .getter
    | .setter => .setter
    | .method => .method,"name",.empty⟩

def Member.allowed (m : Member) (s : World) :=
  match m with
  | .getter true _ => s.helper
  | _ => true

def place (p : Nat) (s : World) (m : Member) : Option World := do
  guard (m.allowed s)
  let next ← SmClassMembers.place p ⟨s.heap,[]⟩ m.metadata
  let [entry] := next.closures | none
  pure {s with heap:=next.heap,bodies:=(entry.id,m)::s.bodies}

def Placed (p : Nat) (s : World) (m : Member) (u : World) :=
  m.allowed s = true ∧ ∃ h f,
    SmClassMembers.Placed p ⟨s.heap,[]⟩ m.metadata ⟨h,[f]⟩ ∧
    u = {s with heap:=h,bodies:=(f.id,m)::s.bodies}

theorem place_iff {p s m u} : place p s m = some u ↔ Placed p s m u := by
  constructor
  · intro ok
    obtain ⟨_,gate,a⟩ := unpack ok
    obtain ⟨⟨h,xs⟩,installed,done⟩ := unpack a
    cases xs with
    | nil => cases done
    | cons f fs =>
      cases fs <;> cases done
      exact ⟨guarded gate,h,f,SmClassMembers.place_iff.mp installed,rfl⟩
  · rintro ⟨gate,_,_,defined,rfl⟩
    exact repack (held gate) (repack (SmClassMembers.place_iff.mpr defined) rfl)

theorem Placed.home {p s m t} (ok : Placed p s m t) :
    ∃ f, find f t.bodies = some m ∧
      ∃ h, SmClassMembers.Placed p ⟨s.heap,[]⟩ m.metadata ⟨h,[⟨f,p+1,m.metadata⟩]⟩ := by
  obtain ⟨_,h,f,installed,rfl⟩ := ok
  refine ⟨f.id,?_,h,?_⟩
  · change (if f.id = f.id then some m else find f.id s.bodies) = _
    rw [ite_eq_left rfl]
  have eq := List.cons.inj installed.2 |>.1
  cases eq
  exact installed

def install (p : Nat) (s : World) : List Member → Option World
  | [] => some s
  | m::ms => do install p (← place p s m) ms

inductive Installed (p : Nat) : World → List Member → World → Prop
  | nil : Installed p s [] s
  | next : Placed p s m t → Installed p t ms u → Installed p s (m::ms) u

theorem install_iff {p s ms u} : install p s ms = some u ↔ Installed p s ms u := by
  constructor
  · induction ms generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons m ms ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (place_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next one _ ih => exact repack (place_iff.mpr one) ih

end JsProof.Test262.SmClassLabels
