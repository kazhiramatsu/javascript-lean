import Test262HarnessDeepHeap

/-!
Literal arguments are evaluated left to right. Array contents are read through indexed properties and collection construction reuses the keyed write and insertion-order visit semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDeep
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def createArray (s : Store) (xs : List V) : Option (V × Store) := do
  let o ← Arrays.literal (some 35) (xs.map some)
  pure (alloc s o (.array xs.length))

theorem created_array {s xs x t} (ok : createArray s xs = some (x,t)) :
    ∃ o, Arrays.literal (some 35) (xs.map some) = some o ∧
      Arrays.lengthOf o = some ((xs.map some).length,true) ∧
      (∀ i, i < Arrays.maxLength → o.own (Assign.indexKey i) =
        (Arrays.slot (xs.map some) i).map Descriptor.fresh) ∧
      x = .object s.heap.nodes.length ∧ slot t s.heap.nodes.length = some (.array xs.length) := by
  obtain ⟨o,built,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨o,built,(Arrays.literal_length built).1,Arrays.literal_slot built,
    rfl,(allocated s o (.array xs.length)).2⟩

def install : List Text → List V → Object → Option Object
  | [],[],o => some o
  | k::keys,v::vs,o => install keys vs (o.put (.string k) (.fresh v))
  | _,_,_ => none

def entry (s : Store) (paired : Bool) (v : V) : Option Keyed.Entry := do
  if paired then
    let .object i := v | none
    let k ← read s i (Assign.indexKey 0)
    let x ← read s i (Assign.indexKey 1)
    pure ⟨Keyed.canonical k,x⟩
  else pure ⟨Keyed.canonical v,Keyed.canonical v⟩

def insertAll (s : Store) (paired : Bool) : List V → Keyed.Table → Option Keyed.Table
  | [],table => some table
  | x::xs,table => do
    let e ← entry s paired x
    insertAll s paired xs (Keyed.write e.key e.value table)

inductive Inserts (s : Store) (paired : Bool) : List V → Keyed.Table → Keyed.Table → Prop where
  | nil : Inserts s paired [] table table
  | cons (read : entry s paired x = some e)
      (bound : Keyed.lookup e.key (Keyed.write e.key e.value table) = some e.value)
      (more : Inserts s paired xs (Keyed.write e.key e.value table) out) :
      Inserts s paired (x::xs) table out

theorem inserted {s paired xs table out} (ok : insertAll s paired xs table = some out) :
    Inserts s paired xs table out := by
  induction xs generalizing table with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨e,read,more⟩ := Assign.bind_some_iff.mp ok
    exact .cons read (Keyed.lookup_write _ _ _) (ih more)

def input (s : Store) : List V → Option (List V)
  | [] => some []
  | [.object i] => do
    let .array n ← slot s i | none
    elements s i n
  | _ => none

def keyed (s : Store) (paired : Bool) (args : List V) : Option (V × Store) := do
  let xs ← input s args
  let table ← insertAll s paired xs []
  pure (alloc s {prototype := some (if paired then 36 else 37)} (.collection paired table))

theorem keyed_visits {s paired args x t} (ok : keyed s paired args = some (x,t)) :
    ∃ xs table, input s args = some xs ∧ Inserts s paired xs [] table ∧
      x = .object s.heap.nodes.length ∧
      slot t s.heap.nodes.length = some (.collection paired table) ∧
      Keyed.Visits table (.openAt 0) (Keyed.elements table) := by
  obtain ⟨xs,actual,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨table,put,last⟩ := Assign.bind_some_iff.mp more
  cases last
  exact ⟨xs,table,actual,inserted put,rfl,
    (allocated s {prototype := some (if paired then 36 else 37)} (.collection paired table)).2,Keyed.visits_all _⟩

def boxed (s : Store) : V → Option (V × Store)
  | .object _ | .primitive .null | .primitive .undef => none
  | v => some (alloc s {prototype := some 38} (.wrapper v))

abbrev Evaluator := Store → Expr → Option (V × Store)

def arguments (eval : Evaluator) : Store → List Expr → Option (List V × Store)
  | s,[] => some ([],s)
  | s,x::xs => do
    let (v,t) ← eval s x
    let (vs,u) ← arguments eval t xs
    pure (v::vs,u)

def eval (strict : Bool) : Nat → Evaluator
  | 0,_,_ => none
  | _+1,s,.literal v => some (.primitive v,s)
  | _+1,s,.ref x => do pure (← fetch strict x s.heap,s)
  | _+1,s,.symbol => some (.symbol s.fresh,{s with fresh := s.fresh+1})
  | n+1,s,.box x => do
    let (v,t) ← eval strict n s x
    boxed t v
  | n+1,s,.array xs => do
    let (items,t) ← arguments (eval strict n) s xs
    createArray t items
  | n+1,s,.fields keys xs => do
    let (items,t) ← arguments (eval strict n) s xs
    let o ← install keys items {prototype := some 0}
    pure (alloc t o .ordinary)
  | n+1,s,.collection paired xs => do
    let (args,t) ← arguments (eval strict n) s xs
    keyed t paired args

theorem fresh_symbols (strict : Bool) (n : Nat) (s : Store) :
    ∃ t u, eval strict (n+1) s .symbol = some (.symbol s.fresh,t) ∧
      eval strict (n+1) t .symbol = some (.symbol (s.fresh+1),u) ∧
      HarnessSelf.equal (.symbol s.fresh) (.symbol (s.fresh+1)) = false := by
  refine ⟨_,_,rfl,rfl,?_⟩
  exact decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self _))

end JsProof.Test262.HarnessDeep
