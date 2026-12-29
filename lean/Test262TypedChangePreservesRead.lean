import Test262TypedChangeSyntax

/-!
Parse a discarded copy, a direct comparison of the original array,
and one or more independent identity tests. The first call and all
later calls share a single lexical receiver. No local getter or callback
is introduced into this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreserves
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ByteConversions (Column)
open TypedChange (Action Row)

open KeyedTable.Read (take Reader)
open TypedWith.Read (arrow close compare ctor)
open TypedChange.Read (array op)

abbrev Tokens := TypedChange.Tokens
def lexAll := TypedChange.lexAll

structure Program where
  initial : Column
  ignored : Action
  compared : Column
  probes : List Action
  deriving Repr, Lean.ToExpr

def readAction : Reader Action := fun ts => do
  let (a,t) ← op false (← take [.word "ta"] ts)
  match a with
  | .replace (.number _) (.number _) | .reverse | .sort false => return (a,t)
  | _ => none

def probes : Nat → Tokens → Option (List Action)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take close t then return []
    let (step,t) ← readAction (← take [.word "assert",.dot,.word "notSameValue",.lp] t)
    let t ← take [.comma,.word "ta",.rp,.semi] t
    return step :: (← probes n t)

def parse (ts : Tokens) : Option Program := do
  let (initial,t) ← array (← take (ctor "ta") (← arrow ts))
  let (ignored,t) ← readAction (← take [.rp,.rp,.semi] t)
  let (before,t) ← array (← take [.word "ta",.comma] (← take compare (← take [.semi] t)))
  return ⟨initial,ignored,before,← probes 9 (← take [.rp,.semi] t)⟩

def row (xs : Column) (a : Action) : Row :=
  ⟨.literal true xs,a,(TypedChange.apply xs a).getD []⟩

def verify (p : Program) :=
  (decide (p.initial = p.compared) && !p.probes.isEmpty) &&
    (p.ignored::p.probes).all fun a => (row p.initial a).valid
end JsProof.Test262.TypedChangePreserves
