import Test262ArrayShadowSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayShadow
open KeyOperand (Tokens)
open DescriptorScripts (Action)

structure Scope where
  arrays : List String := [intrinsic]
  attrs : List String := []

def Scope.fresh (s : Scope) (x : String) :=
  BoundInvocation.identifier x && !s.arrays.contains x && !s.attrs.contains x

def known (s : Scope) : Term → Bool
  | .name x => s.attrs.contains x
  | .literal => true
  | .field prior _ _ => known s prior
  | _ => false

def props (s : Scope) : Term → Bool
  | .literal => true
  | .field old _ rhs => props s old && known s rhs
  | _ => false

def applies (s : Scope) : Action → Bool
  | .evaluate (.apply (.define false) (.name x) _ d) => s.arrays.contains x && known s d
  | .evaluate (.apply .defineMany (.name x) d _) => s.arrays.contains x && props s d
  | .evaluate (.apply .prevent (.name x) ..) => s.arrays.contains x
  | .write (.name x) .. => x == intrinsic
  | _ => false

def advance (s : Scope) : Command → Option Scope
  | .declare x (.array _) => do
    guard (s.fresh x)
    return { s with arrays := x::s.arrays }
  | .declare x (.record _) => do
    guard (s.fresh x)
    return { s with attrs := x::s.attrs }
  | .act a => if applies s a then some s else none

def visible (s : Scope) : Term → Bool
  | .member (.name x) _ | .apply .own (.name x) .. => s.arrays.contains x
  | .typeOf v => visible s v
  | _ => false

def valid (s : Scope) : Program → Bool
  | [] => true
  | .perform c :: rest =>
    match advance s c with
    | some t => valid t rest
    | none => false
  | .throws cs :: rest => (cs.foldlM advance s).isSome && valid s rest
  | .inspect (.same _ e _) :: rest | .inspect (.check e) :: rest => visible s e && valid s rest
  | _ => false

def relevant : Step → Bool
  | .perform (.act (.evaluate (.apply (.define _) ..))) => true
  | .perform (.act (.evaluate (.apply .defineMany ..))) => true
  | .throws .. | .inspect .. => true
  | _ => false

def parse (ts : Tokens) : Option Program := do
  let p ← collect 64 ts
  guard (valid {} p && p.any relevant)
  return p

theorem scoped_program {ts p} (yes : parse ts = some p) :
    collect 64 ts = some p ∧ valid {} p = true ∧ p.any relevant = true := by
  unfold parse at yes
  obtain ⟨a,ok,tail⟩ := Objects.Assign.bind_some_iff.mp yes
  obtain ⟨checked,eq⟩ := DescriptorScripts.guard_then.mp tail
  cases eq
  exact ⟨ok,Bool.and_eq_true_iff.mp checked⟩

end JsProof.Test262.ArrayShadow
