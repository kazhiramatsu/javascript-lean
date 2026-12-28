import ObjectArraySearchStop
import Test262ArrayHostRealm
import Test262ArrayBarrierObserved

/-!
Search with a getter that tries to delete a nonconfigurable element
through a length assignment. The rule is mode-sensitive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayProbes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (source control expected arrayProto)
open Assign (lengthKey indexKey)
open ArraySearch (Method Request Trail Searches)
open ArrayBarrier (Getters Phase Memory Snapshot install installed matching retained_snapshot
  Retained call base field Installed)
open ArrayHost (methodName methodRef)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorCells.lexAll

structure Program where
  input : IteratorCells.Elements
  defs : Getters
  method : Method
  operand : Datum
  want : Datum
  deriving Repr, Lean.ToExpr

def parse (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "arr" t
  let (g,t) ← ArrayBarrier.Read.definitions xs.length t
  let (m,t) ← ArrayHost.Read.method (← take (same ++ [.word "arr",.dot]) t)
  let (v,t) ← value (← take [.lp] t)
  let (want,t) ← value (← take [.rp,.comma] t)
  let [] ← endAssertion t | none
  return ⟨xs,g,m,v,want⟩

def Program.begin (p : Program) : Memory :=
  ⟨(ArrayHost.base (literal p.input)).nodes,.initial⟩

def Program.setup (p : Program) : Option Memory := do
  let h ← install p.begin p.defs.fixed control false
  install h p.defs.trigger expected true

def Program.request (p : Program) : Request := ⟨p.method,.object source,.primitive p.operand,none⟩

def Program.search (p : Program) (strict : Bool) (h : Memory) :=
  ArraySearch.run (base p.defs strict) h p.request p.input.length

def normal (p : Program) (a : Trail Phase) :=
  match a.result,a.heap.extra with
  | .normal (some i),.consumed snap =>
    matching p.defs snap && decide (i = p.defs.fixed) &&
      Properties.same (ArraySearch.answer p.method (some i)) (.primitive p.want)
  | _,_ => false

def rejected (p : Program) (b : Trail Phase) :=
  match b.result,b.heap.extra with
  | .typeError,.resized snap =>
    matching p.defs snap && decide (b.keys.getLast? = some p.defs.trigger)
  | _,_ => false

def Program.run (p : Program) : Option (Trail Phase × Trail Phase) := do
  let h ← p.setup
  guard (field h source (key (methodName p.method)) (.object (methodRef p.method)))
  let a ← p.search false h
  guard (normal p a)
  let b ← p.search true h
  guard (rejected p b)
  return (a,b)

variable {p : Program} {a b : Trail Phase} {h : Memory}

theorem descriptors (ready : p.setup = some h) :
    ∃ t, Installed p.begin p.defs.fixed control false t ∧
      Installed t p.defs.trigger expected true h := by
  obtain ⟨_,first,last⟩ := unpack ready
  exact ⟨_,installed first,installed last⟩

theorem observed (ok : normal p a = true) :
    ∃ snap, a.heap.extra = .consumed snap ∧ Retained p.defs snap ∧
      a.result = .normal (some p.defs.fixed) ∧
      Properties.same (ArraySearch.answer p.method (some p.defs.fixed)) (.primitive p.want) = true := by
  unfold normal at ok
  split at ok
  next i s found phase =>
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨match_,rfl⟩,answer⟩ := ok
    exact ⟨s,phase,retained_snapshot match_,found,answer⟩
  next => cases ok

theorem abrupt (ok : rejected p b = true) :
    ∃ snap, b.heap.extra = .resized snap ∧ Retained p.defs snap ∧
      b.result = .typeError ∧ b.keys.getLast? = some p.defs.trigger := by
  unfold rejected at ok
  split at ok
  next s failed phase =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨s,phase,retained_snapshot ok.1,failed,ok.2⟩
  next => cases ok
end JsProof.Test262.ArrayProbes
