import Test262ModuleImportReaction
import Test262ModuleCoordinationSyntax
import Test262ModuleTree

/-!
A fresh entry imports a single async module. The entry can wait
directly or attach a pair of chained handlers. The consumer compares
any non-empty sequence of namespace properties with primitive literals.
Reject scripts with more behavior in the success callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleImportValues
open Values
open ModuleTree (Source)

abbrev Checks := List (String × Datum)
structure Client where
  target : String
  fields : Checks
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take literal)
open ModuleSourceRealm.Read (same ending)
open ModuleCoordination.Read (arrow specifier)

def request (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← specifier (← take [.word "import",.lp] ts)
  return (name,← take [.rp] t)

def checks : Nat → Reader Checks
  | 0,_ => none
  | n+1,ts => do
    let some t := take (same ++ [.word "ns",.dot]) ts | return ([],ts)
    let ⟨.word x,_⟩ :: ⟨.comma,_⟩ :: t := t | none
    let (v,t) ← literal t
    let (rest,t) ← checks n (← ending t)
    return ((x,v)::rest,t)

def client (chain : Bool) (ts : Tokens) : Option Client := do
  let head ← if chain then some ts else take [.word "var",.word "ns",.eq,.word "await"] ts
  let (target,t) ← request head
  let t ← if chain then do
    let t ← take [.dot,.word "then",.lp,.word "ns"] t
    take [.lc] (← arrow t)
  else take [.semi] t
  let (fields,t) ← checks (t.length+1) t
  guard (!fields.isEmpty)
  let [] ← if chain then take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,
      .word "$DONE",.rp,.semi] t else take [.word "$DONE",.lp,.rp,.semi] t | none
  return ⟨target,fields⟩

-- Restrict the loaded module to data exports, direct awaits and
-- statically unreachable rejections. No unmodelled thenable or mutation.
def operand : ModuleTree.Input → Bool
  | .value _ | .resolved _ => true
  | _ => false

def pureBody : ModuleTree.Instr → Bool
  | .suspend value | .publish _ true value => operand value
  | .unreachable _ => true
  | _ => false

def shape (s : Source) : Bool :=
  s.requests.isEmpty && s.body.all pureBody

theorem shape_ok {s : Source} (ok : shape s = true) :
    s.requests = [] ∧ ∀ i ∈ s.body, pureBody i = true := by
  rw [shape,Bool.and_eq_true,List.isEmpty_iff] at ok
  exact ⟨ok.1,ModuleTree.all_checked ok.2⟩

end Read
end JsProof.Test262.ModuleImportValues
