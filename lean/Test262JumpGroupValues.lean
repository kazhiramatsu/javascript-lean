import Test262JumpGroupBody
import Test262ForOfArraySteps

/-!
Array value iteration on a pristine literal. The accelerated fold corresponds to an actual direct Array iterator pull and continuing transfer per element, followed by a final done pull. The grammar provides no iterator mutations or escaping transfers here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)
open GeneratorMeta (num unpack repack)
open ForOf.Sparse (Pull realm Literal literal_step elementAt Slots)
open Objects.Arrays (maxLength)

abbrev Use := Objects.Value → Act

/-- Accept exhaustion or a continuing body only. A non-local exit would
need IteratorClose, so it cannot be silently accepted by this evaluator. -/
def drain (a : Use) (xs : Slots) : Nat → Nat → Atom → State → Option Out
  | 0,_,prior,s => some (.normal (some prior),s)
  | n+1,i,prior,s => do
    let (exit,t) ← a (elementAt xs i) s
    let v ← TryLoop.carry prior exit
    drain a xs n (i+1) v t

inductive Drain (o : Objects.Object) (a : Use) : Nat → Nat → Atom → State → Out → Prop
  | done : Pull .direct o i (.done,realm o) →
      Drain o a 0 i prior s (.normal (some prior),s)
  | more : Pull .direct o i (.value x,realm o) →
      a x s = some (exit,t) → TryLoop.carry prior exit = some v →
      Drain o a n (i+1) v t out → Drain o a (n+1) i prior s out

theorem drain_iff {o xs n i a prior s out} (literal : Literal xs o)
    (small : xs.length ≤ maxLength) (bound : i+n = xs.length) :
    drain a xs n i prior s = some out ↔ Drain o a n i prior s out := by
  induction n generalizing i prior s with
  | zero =>
    change i = xs.length at bound
    constructor
    · intro h
      cases h
      exact .done (.endOf (Objects.Arrays.literal_length literal).1 (Nat.le_of_eq bound.symm))
    · intro h;cases h;rfl
  | succ n ih =>
    have rest : i+1+n = xs.length := by rw [Nat.add_assoc,Nat.add_comm 1 n];exact bound
    have inside : i < xs.length := rest ▸ Nat.le_add_right (i+1) n
    have pull : Pull .direct o i (.value (elementAt xs i),realm o) :=
      (literal_step literal inside small .direct).1
    rw [drain]
    constructor
    · intro h
      obtain ⟨⟨e,t⟩,hit,rem⟩ := unpack h
      obtain ⟨v,carry,next⟩ := unpack rem
      exact .more pull hit carry ((ih rest).mp next)
    · intro h
      cases h with
      | more step hit carry next =>
        have eq := pull.unique step
        cases eq
        exact repack hit (repack carry ((ih rest).mpr next))

def triple : Slots := [some (num 0),some (num 0),some (num 0)]

def byValue (target : String) (msg : Text) (ls : List String) : Use :=
  fun v s => TryLoop.adapt ls (increment target msg) {s with value := some v}

def valueLoop (target : String) (msg : Text) : Item :=
  fun ls => drain (byValue target msg ls) triple 3 0 .undef

def Drained (target : String) (msg : Text) (ls : List String) (s : State) (out : Out) :=
  ∃ o e, Literal triple o ∧
    Drain o (byValue target msg ls) 3 0 .undef s (e,out.2) ∧ finish ls e = out.1

theorem values_iff {target msg ls s out} :
    wrap ls (valueLoop target msg) [] s = some out ↔ Drained target msg ls s out := by
  obtain ⟨r,t⟩ := out
  rw [wrapped_iff,List.nil_append]
  have small : triple.length ≤ maxLength := by decide
  constructor
  · rintro ⟨e,hit,closed⟩
    have literal := ForOf.Sparse.build small
    exact ⟨_,e,literal,(drain_iff literal small (i := 0) (n := 3) rfl).mp hit,closed⟩
  · rintro ⟨o,e,literal,ran,closed⟩
    exact ⟨e,(drain_iff literal small (n := 3) (i := 0) rfl).mpr ran,closed⟩

theorem all_values {target ls} (known : target ∈ ls) (msg : Text) (s : State) :
    wrap ls (valueLoop target msg) [] {s with count := 0} =
      some (.normal (some (.number 2)),{s with count := 3,value := some (num 0)}) := by
  apply wrapped_iff.mpr
  refine ⟨.normal (some (.number 2)),?_,normal _ _⟩
  unfold valueLoop
  rw [drain]
  refine repack (continues known msg _ (show 1 ≤ 2^53 by decide))
    (repack (x := Atom.number 0) rfl ?_)
  rw [drain]
  refine repack (continues known msg _ (show 2 ≤ 2^53 by decide))
    (repack (x := Atom.number 1) rfl ?_)
  rw [drain]
  exact repack (continues known msg _ (show 3 ≤ 2^53 by decide))
    (repack (x := Atom.number 2) rfl rfl)

end JsProof.Test262.JumpGroup
