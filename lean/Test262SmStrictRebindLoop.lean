import Test262SmStrictRebindReason

/-!
The loop counter increases once for each checked direct eval. Each thrown SyntaxError is fresh in the caught-error projection. Repeated strings still produce separate errors. The source array is not mutated by the parsed body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictRebind
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open TryCatch (World)
open SmStrictSyntax (Shape Decoded analyze mode decoded_iff Id)


structure Step (m : Bool) (s : Text) (h u : World) : Prop where
  evidence : Invalid s
  direct : EvalResult.Performs (SmCaught.engine bad) true ⟨m,true⟩
    (.primitive (.text s)) h .syntaxError h
  caught : SmCaught.Checked h u

inductive Loop (m : Bool) (size : Nat) : Nat → Program → World → World → Prop
  | stop : Loop m size size [] h h
  | more : i < size → Step m s h u → Loop m size (i+1) xs u t → Loop m size i (s::xs) h t

theorem Loop.checks {m n i xs h t} (ok : Loop m n i xs h t) :
    i + xs.length = n ∧ SmCaught.Checks xs.length h t := by
  induction ok with
  | stop => exact ⟨rfl,.zero⟩
  | more _ head _ ih =>
    refine ⟨?_,.succ head.caught ih.2⟩
    rw [List.length_cons,Nat.add_succ]
    rw [Nat.succ_add] at ih
    exact ih.1

theorem Loop.each {m n i xs h t} (ok : Loop m n i xs h t) {s} (mem : s ∈ xs) :
    ∃ a b, Step m s a b := by
  induction ok with
  | stop => cases mem
  | more _ head _ ih =>
    cases mem with
    | head => exact ⟨_,_,head⟩
    | tail _ seen => exact ih seen

theorem enter (m : Bool) {n i xs h} (count : i + List.length xs = n)
    (ok : ∀ s ∈ xs, Invalid s) (ready : SmCaught.Ready h) : ∃ t, Loop m n i xs h t := by
  induction xs generalizing i h with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at count
    cases count
    exact ⟨_,.stop⟩
  | cons s xs ih =>
    have first := ok s (.head _)
    have tail : ∀ value ∈ xs, Invalid value := fun v hv => ok v (.tail _ hv)
    have next : i + 1 + xs.length = n := by rw [Nat.succ_add];exact count
    obtain ⟨t,rest⟩ := ih next tail ready.after
    have lt : i < n := next ▸ Nat.le_add_right _ _
    obtain ⟨_,_,_,all⟩ := first
    exact ⟨t,.more lt ⟨ok _ (.head _),all m true h,ready.caught⟩ rest⟩

def approved (xs : Program) : Bool := !xs.isEmpty && xs.all bad

def Runs (xs : Program) :=
  xs ≠ [] ∧ ∀ m, ∃ t, Loop m xs.length 0 xs HarnessSelf.initial t

theorem all_iff {xs : Program} : xs.all bad = true ↔ ∀ s ∈ xs, bad s = true := by
  induction xs with
  | nil => exact ⟨(fun _ _ mem => nomatch mem),fun _ => rfl⟩
  | cons s xs ih =>
    rw [List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,tail⟩ v mem
      cases mem with
      | head => exact first
      | tail _ seen => exact tail v seen
    · intro ok
      exact ⟨ok s (.head _),fun v seen => ok v (.tail _ seen)⟩

theorem approved_iff {xs} : approved xs = true ↔ Runs xs := by
  rw [approved,Bool.and_eq_true,Bool.not_eq_true',all_iff]
  constructor
  · rintro ⟨some,all⟩
    refine ⟨?_,fun m => enter m (Nat.zero_add _) (fun s mem => bad_iff.mp (all s mem)) SmCaught.initial⟩
    intro emp
    cases emp;cases some
  · rintro ⟨nonempty,run⟩
    obtain ⟨_,pass⟩ := run false
    refine ⟨?_,fun s mem => ?_⟩
    · cases xs with
      | nil => exact nomatch nonempty rfl
      | cons => rfl
    · obtain ⟨_,_,a⟩ := pass.each mem
      exact bad_iff.mpr a.evidence

theorem Runs.count {xs} (ok : Runs xs) (mode : Bool) :
    ∃ t, Loop mode xs.length 0 xs HarnessSelf.initial t ∧
      t.nodes.length = HarnessSelf.initial.nodes.length + xs.length ∧
      t.extra = HarnessSelf.initial.extra ∧
      ∀ i o, HarnessSelf.initial.node i = some o → t.node i = some o := by
  obtain ⟨t,steps⟩ := ok.2 mode
  exact ⟨t,steps,steps.checks.2.state⟩

end JsProof.Test262.SmStrictRebind
