import Test262IteratorResizeCallback
import Test262IteratorFragments

/-!
A declaration establishes either the shared callback or the find
forwarding function. Every complete outer loop has to use that same
declaration. The only fragment boundaries are after a closed function
or a closed loop. Preserve the LF and all trivia at each such boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Staged
open IteratorFragments (Spells Chunk)

deriving instance DecidableEq for Reply
deriving instance DecidableEq for Handler

inductive Item where
  | declaration
  | loop (c : Case)
  deriving Lean.ToExpr

def header (ts : Tokens) : Option (Option Handler) := do
  if let some [] := Read.helper ts then return none
  let (h,[]) ← Read.handler false (← Read.shared ts) | none
  return some h

def read (outer : Option Handler) (s : String) : Option Item := do
  let .ok ts := lexAll s | none
  if let some h := header ts then
    guard (h = outer)
    return .declaration
  let (c,[]) ← Read.scenario outer ts | none
  return .loop c

def body : Nat → List Item → Option (List Case)
  | _,[] => some []
  | n+1,.loop c::rest => (body n rest).map (c :: ·)
  | _,_ => none

def assemble : List Item → Option Program
  | .declaration :: rest => do
    let cases ← body 8 rest
    guard (!cases.isEmpty)
    return ⟨cases⟩
  | _ => none

theorem empty : ([] : List Case).all Case.check = true := rfl

theorem cons (c : Case) (rest : List Case)
    (ok : c.check = true) (tail : rest.all Case.check = true) :
    (c :: rest).all Case.check = true := by rw [List.all_cons,ok,tail];rfl

theorem checked (p : Program) (first : (!p.cases.isEmpty) = true)
    (all : p.cases.all Case.check = true) : p.both = true :=
  Bool.and_eq_true_iff.mpr ⟨first,all⟩

structure Certificate (s : String) where
  outer : Option Handler
  tree : Chunk (read outer) true s
  program : Program
  parse : assemble tree.items = some program
  executed : program.both = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source outer items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells (read outer) true items source ∧
    assemble items = some p ∧ Passed p

theorem passBoth {src pre source : String} (cert : Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨pre,source,_,_,_,congrArg (script mode) bind,comment,cert.tree.source,
    cert.parse,check_iff.mp cert.executed⟩

end Staged
end JsProof.Test262.IteratorResizeCallback
