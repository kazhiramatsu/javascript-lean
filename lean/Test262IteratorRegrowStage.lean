import Test262IteratorRegrow
import Test262IteratorFragments

/-!
Fragmented replay for the resizable-buffer loop. The same lexer and
sub-readers consume each complete production through its last token.
A fragment ends at a semicolon or closing brace. The only open scope
is the constructor loop and it must close once, at the end. No split
can introduce an ASI decision, move a return operand or continue a
line comment across the next production.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow.Staged
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorFragments (Spells Chunk)
open IteratorResize (Site Buffer written)
open IteratorResize.Read (width site loop helper)
open KeyedTable.Read (take)

inductive Item where
  | forward
  | consumeEntries
  | consumeValues
  | allocate (n : Nat)
  | declare (s : Site)
  | populate (n : Nat)
  | action (c : Command)
  | finish
  deriving Repr, Lean.ToExpr

def read (k : Kind) (s : String) : Option Item := do
  let .ok ts := lexAll s | none
  if let some [] := take helper ts then return .forward
  if let some [] := Read.entryHeader ts then return .consumeEntries
  if let some [] := take Read.valuesHeader ts then return .consumeValues
  if let some t := take loop ts then
    let (n,t) ← width (← take [.word "CreateResizableArrayBuffer",.lp] t)
    let (limit,t) ← width (← take [.comma] t)
    guard (limit = 8)
    let [] ← take [.rp,.semi] t | none
    return .allocate n
  if let some (v,[]) := site ts then return .declare v
  if let some t := take [.word "const",.word "taWrite",.eq,.word "new",
      .word "ctor",.lp,.word "rab",.rp,.semi] ts then
    let (n,[]) ← Read.fill t | none
    return .populate n
  if let some [] := take [.rc] ts then return .finish
  let (c,[]) ← Read.command k ts | none
  return .action c

def commands : Nat → List Item → Option (List Command)
  | _+1,[.finish] => some []
  | fuel+1,.action c :: rest => (commands fuel rest).map (c :: ·)
  | _,_ => none

def consumer : Kind → List Item → Option (List Item)
  | .entry,.forward :: .consumeEntries :: xs => some xs
  | .value,.consumeValues :: xs => some xs
  | .key,xs => some xs
  | _,_ => none

def assemble (k : Kind) (xs : List Item) : Option Program := do
  let .allocate n :: .declare ⟨.fixed,a⟩ :: .declare ⟨.offset,b⟩ ::
      .declare ⟨.tracking,c⟩ :: .declare ⟨.trackingOffset,d⟩ ::
      .populate m :: rest ← consumer k xs | none
  guard (n = m)
  return ⟨k,n,⟨a,b,c,d⟩,← commands 64 rest⟩

structure Snapshot (s : String) where
  kind : Kind
  tree : Chunk (read kind) true s
  program : Program
  parse : assemble kind tree.items = some program

/- Check each command against its exact input buffer. A rewrite reuses
the original writer and a resize retains the entire previous buffer
term, so the model cannot silently repopulate a discarded suffix. -/
def Complete (p : Program) (s : Buffer) (cmds : List Command) : Prop :=
  ∃ z, execute p cmds s = some z

theorem stop (p : Program) (s : Buffer) : Complete p s [] := ⟨s,rfl⟩

theorem more (p : Program) (s t : Buffer) (cmd : Command) (rest : List Command)
    (hit : step p s cmd = some t) (next : Complete p t rest) : Complete p s (cmd :: rest) := by
  obtain ⟨z,ok⟩ := next
  refine ⟨z,?_⟩
  rw [execute,hit]
  exact ok

theorem evaluated (p : Program) (valid : p.enabled = true)
    (body : Complete p (written p.initial) p.commands) : p.both = true := by
  obtain ⟨z,ok⟩ := body
  apply check_iff.mpr
  refine ⟨z,run_iff.mp ?_⟩
  rw [Program.run,ite_eq_left valid]
  exact ok

structure Certificate (s : String) extends Snapshot s where
  checked : program.both = true

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body k items p z, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Spells (read k) true items body ∧
    assemble k items = some p ∧ Passed p z

theorem passBoth {src header body : String} (snapshot : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (checked : snapshot.program.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨header,body,_,_,_,z,congrArg (script mode) bind,comment,snapshot.tree.source,
    snapshot.parse,ran⟩
end JsProof.Test262.IteratorRegrow.Staged
