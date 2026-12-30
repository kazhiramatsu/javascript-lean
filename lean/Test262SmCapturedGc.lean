import Test262SmCapturedGcClosure
import Test262SmCapturedGcRead

/-!
Three collections followed by calls to the same escaped closure. A universal statement over collectors preserving root identity and value has a converse witnessed by the identity collector.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmCapturedGc
open Objects
open Values (Number)
open GeneratorMeta (V num Store objectProto)
open GeneratorControl (Flow)

def seed (id : Nat) (heap : Store) : Memory := ⟨id,0,none,heap⟩

def Output (p : Program) := [p.first,p.second,p.third]

def Observed (p : Program) (gc : Collector) (id : Nat) (heap : Store) (xs : List Nat) :=
  ∃ h t u out,
    Drain p.count (begin p.count (seed id heap)) 0 h ∧
    Recurses .wide [] p.wide h (num 0) t ∧
    Recurses .narrow [] p.narrow t (num 0) u ∧
    query gc 3 0 u = some (xs,out) ∧
    out.foo = some id ∧ out.cell = id ∧ out.x = p.count+3

theorem values_iff {p : Program} {gc : Collector} (safe : Keeps gc) (id : Nat) (heap : Store)
    (xs : List Nat) :
    Observed p gc id heap xs ↔ xs = [p.count,p.count+1,p.count+2] := by
  obtain ⟨h,drained,value,cell,published⟩ := drain p.count (seed id heap)
  change h.x = 0 + p.count at value
  rw [Nat.zero_add] at value
  change h.cell = id at cell
  change h.foo = some id at published
  have link : h.foo = some h.cell := by rw [published,cell]
  obtain ⟨out,reads,root,key,total⟩ := observable safe 3 0 link
  rw [value] at reads total
  rw [cell] at key
  rw [key] at root
  constructor
  · rintro ⟨a,b,c,d,got,wide,narrow,seen,_⟩
    have same := got.unique drained
    have first := wide.intact.2
    have second := narrow.intact.2
    rw [second,first,same,reads] at seen
    exact (Prod.mk.inj (Option.some.inj seen)).1.symm
  · rintro rfl
    exact ⟨h,h,h,out,drained,recurses _ _ _ _,recurses _ _ _ _,reads,root,key,total⟩

def Bounded (p : Program) := p.count ≤ 512 ∧ p.wide ≤ 512 ∧ p.narrow ≤ 512

def Runs (p : Program) :=
  Bounded p ∧ ∀ gc, Keeps gc → ∀ id heap, Observed p gc id heap (Output p)

def approved (p : Program) :=
  decide (p.count ≤ 512) && decide (p.wide ≤ 512) && decide (p.narrow ≤ 512) &&
    Nat.beq p.first p.count && Nat.beq p.second (p.count+1) && Nat.beq p.third (p.count+2)

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  unfold approved
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨count,left⟩,right⟩,a⟩,b⟩,c⟩
    refine ⟨⟨count,left,right⟩,fun gc safe i heap => (values_iff safe i heap _).mpr ?_⟩
    rw [Output,a,b,c]
  · rintro ⟨⟨count,left,right⟩,all⟩
    have same := (values_iff retain_keeps 0 GeneratorMeta.intrinsicHeap _).mp
      (all retain retain_keeps 0 GeneratorMeta.intrinsicHeap)
    obtain ⟨a,more⟩ := List.cons.inj same
    obtain ⟨b,more⟩ := List.cons.inj more
    exact ⟨⟨⟨⟨⟨count,left⟩,right⟩,a⟩,b⟩,(List.cons.inj more).1⟩

theorem counters_exact {p : Program} (ok : Runs p) {i} (used : i ≤ p.count+3) :
    (Number.ofNat i).finiteUnits = some (false,i*2^1074) :=
  exact_index used (Nat.le_trans (Nat.add_le_add_right ok.1.1 3) (by decide))

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmCapturedGc
