import Test262ModuleThenCaller
import ObjectRules

/-!
A default export may inspect an object literal's declared key with in.
Only this own-property case is admitted. The result is invariant in the
fresh object's prototype and the preceding heap. The private var cannot
be read again by the closed namespace consumer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Objects

structure Literal where
  name : String
  key : Text
  value : Datum
  deriving DecidableEq, Repr

def Literal.object (x : Literal) (parent : Option ObjectId) :=
  let o : Object := { prototype := parent }
  o.put (.string x.key) (.fresh (.primitive x.value))

def Literal.own (x : Literal) : Bool :=
  ((x.object none).own (.string x.key)).isSome

theorem Literal.own_key (x : Literal) (parent : Option ObjectId) :
    (x.object parent).own (.string x.key) = some (.fresh (.primitive x.value)) :=
  Object.own_put _ _ _

theorem Literal.present (x : Literal) : x.own = true := by
  rw [own,own_key]
  rfl

theorem Literal.search {S} (h : Heap S) (parent : Option ObjectId) (x : Literal) (n : Nat) :
    let alloc := h.allocate (x.object parent)
    Search alloc.2 alloc.1 (.string x.key) (n+1)
      (some ⟨alloc.1,.fresh (.primitive x.value)⟩) :=
  .own (h.node_allocate _) (x.own_key parent)

namespace Read
open ModuleAsync.Read (take name)

def literalObject (ts : Tokens) : Option (Literal × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  let ⟨.word key,_⟩ :: t ← take [.eq,.lc] t | none
  guard (key != "__proto__")
  let (d,t) ← ModuleLive.Parse.literal (← take [.colon] t)
  let ⟨.str query,_⟩ :: t ← take [.rc,.semi,.word "export",.word "default"] t | none
  guard (decide (query = (bytes key).map Char.toNat))
  return (⟨x,query,d⟩,← take [.word "in",.word x,.semi] t)

def membershipCode (x : Literal) : ModuleLive.Code :=
  ModuleLive.Parse.declare .primary "*default*" (.lexical true (.literal (.flag x.own)))

def contains (ts : Tokens) : Option (ModuleLive.Code × Program) := do
  let (x,t) ← literalObject ts
  let (p,[]) ← direct {} .immediate t | none
  return (membershipCode x,p)

end Read

end JsProof.Test262.ModuleThen
