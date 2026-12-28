import Test262RegExpCollectStep

/-! Collect full matches in a fresh array. The expected array is built
separately, strictly before the loop. It never determines the number of
exec calls or the fuel. The checking for-loop has the left array as its
guard, so every observed pair has the order used in the source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCollect
open Objects
open Values (Number Datum Text)
open StringScripts (World proto)
open RegExpIterator (functionPrototype)
open RegExpArray (Pair compare Compared compared guardAt loop)
open RegExpExecArguments (read Saw saw)
open PrimitiveHome (key)

structure Program where
  source : RegExpSyntax.Literal
  expected : List Datum
  input : Text
  bound : Option Nat
  deriving Lean.ToExpr

def entries (p : Program) : Arrays.Slots :=
  p.expected.map (fun d => some (.primitive d))

def fn := RegExpOperand.initial.nodes.length

def initial : World :=
  let h := RegExpOperand.initial
  let array := (h.node 1).getD {}
  let t := (h.allocate (proto functionPrototype)).2
  t.setNode 1 (array.put (key "push") (BoxedBrand.link fn))

def start (p : Program) :=
  let (c,h) := RegExpCursor.create p.source initial
  let (i,t) := h.allocate (Arrays.build (some 1) 0 [])
  (Loop.mk c ⟨i,fn⟩ p.input p.bound,t)

def prepare (p : Program) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some 1) (entries p)
  return (start p).2.allocate o

def Prepared (p : Program) (i : ObjectId) (h : World) :=
  ∃ o, Arrays.literal (some 1) (entries p) = some o ∧
    (start p).2.allocate o = (i,h) ∧ (start p).2.node i = none ∧
    h.node i = some o ∧ Arrays.lengthOf o = some (p.expected.length,true) ∧
    (∀ k, k < Arrays.maxLength → o.own (Assign.indexKey k) =
      (Arrays.slot (entries p) k).map Descriptor.fresh)

theorem prepared (ok : prepare p = some (i,h)) : Prepared p i h := by
  obtain ⟨o,lit,done⟩ := Assign.bind_some_iff.mp ok
  have count := (Arrays.literal_length lit).1
  rw [entries,List.length_map] at count
  have alloc : (start p).2.allocate o = (i,h) := Option.some.inj done
  have old := (start p).2.allocate_fresh o
  have new := (start p).2.node_allocate o
  rw [alloc] at old new
  exact ⟨o,lit,alloc,old,new,count,Arrays.literal_slot lit⟩

inductive Iterated (h : World) (p : Pair) (size : Nat) : Nat → Prop where
  | done : Saw h p.actual Assign.lengthKey (.number (.ofNat size)) →
      guardAt size size = false → Iterated h p size size
  | step : Saw h p.actual Assign.lengthKey (.number (.ofNat size)) →
      guardAt i size = true → Compared h p (Assign.indexKey i) →
      Iterated h p size (i+1) → Iterated h p size i

theorem iterated (safe : size ≤ 2^53)
    (length : Saw h p.actual Assign.lengthKey (.number (.ofNat size)))
    (bound : i+n = size) (ok : loop h p i n = true) : Iterated h p size i := by
  induction n generalizing i with
  | zero =>
    have same : i = size := bound
    subst i
    exact .done length (by rw [guardAt,Number.natural_lt safe safe,decide_eq_false (Nat.lt_irrefl _)])
  | succ n ih =>
    have less : i < size := by rw [← bound,Nat.add_succ];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have within := Nat.le_trans (Nat.le_of_lt less) safe
    obtain ⟨item,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .step length ?_ (compared item) (ih ?_ rest)
    · rw [guardAt,Number.natural_lt within safe,decide_eq_true less]
    · rw [Nat.succ_add,← Nat.add_succ];exact bound

def inspect (h : World) (p : Pair) (n : Nat) :=
  (compare h p Assign.lengthKey && read h p.actual Assign.lengthKey (.number (.ofNat n))) &&
    (decide (n ≤ 2^53) && loop h p 0 n)

def Observed (h : World) (p : Pair) (n : Nat) :=
  Compared h p Assign.lengthKey ∧ Iterated h p n 0

theorem observed (ok : inspect h p n = true) : Observed h p n := by
  obtain ⟨sizes,work⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sizes,len⟩ := Bool.and_eq_true_iff.mp sizes
  obtain ⟨safe,rows⟩ := Bool.and_eq_true_iff.mp work
  exact ⟨compared sizes,iterated (of_decide_eq_true safe) (saw len) (Nat.zero_add n) rows⟩

def fuel (p : Program) := match p.bound with
  | none => p.input.length + 2
  | some n => n+1

def execute (p : Program) : Option (Exit × World) := do
  let (i,h) ← prepare p
  let (why,t) ← PostTest.run (step (start p).1) (fuel p) h
  if inspect t ⟨i,(start p).1.log.id⟩ p.expected.length then some (why,t)
  else none

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ i h why t, Prepared p i h ∧ PostTest.Ran (Step (start p).1) h why t ∧
    (∀ n reason u, PostTest.run (step (start p).1) n h = some (reason,u) →
      why = reason ∧ t = u) ∧
    Observed t ⟨i,(start p).1.log.id⟩ p.expected.length

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some result =>
    obtain ⟨⟨i,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨⟨why,t⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next yes =>
      exact ⟨i,h,why,t,prepared ready,PostTest.ran stepped ran,
        fun _ _ _ other => PostTest.unique ran other,observed yes⟩
    next => cases done

end JsProof.Test262.RegExpCollect
