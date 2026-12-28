import ObjectRegExpIdentifierFault
import Test262RegExpUnicodeErrorRun

/-! Read the same SyntaxError and RegExp from the evolving realm.
An independent allocation for each call rules out stale exceptions.
Every previously reachable node is preserved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.RegExpIdentifierError
open Objects
open StringScripts (World)
open RegExpInvalid (ops syntaxName regexpName syntaxPrototype)
open RegExpFault (Input)
open Objects.RegExpIdentifier (invalid rejected Rejected)
open RegExpUnicodeError (Extends next readBack names proto start preserved thrown_name allocated)

def checkOne (x : Input) :=
  (Strings.allowed x.pattern && Strings.allowed x.code) && invalid x.pattern x.code

structure Step (h : World) (x : Input) : Prop where
  errorName : syntaxName.Read h
  constructorName : regexpName.Read h
  primitive : ops.strings.isRegExp h x.value = some (.normal false,h)
  prototype : Get ops.getter h ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
    (.normal (.object ops.proto),h)
  bad : Rejected x.pattern x.code
  throws : RegExpSyntaxError.Raised ops invalid syntaxPrototype x h (next h).1 (next h).2
  expected : (readBack (next h).1).Read (next h).2

theorem step (known : Extends h) (ok : checkOne x = true) : Step h x := by
  obtain ⟨size,bad⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(names known).1,(names known).2,rfl,proto known,rejected bad,
    RegExpSyntaxError.raised rfl (proto known) size bad syntaxPrototype,thrown_name known⟩

theorem Step.stops (ok : Step h x) (k : Objects.Value → World → Option (Outcome StringScripts.State A)) :
    Outcome.after (RegExpSyntaxError.run ops invalid syntaxPrototype x h) k =
      some (.throwValue (.object (next h).1),(next h).2) :=
  RegExpSyntaxError.interrupted ok.throws k

abbrev Program := List Input

inductive Ran : World → Program → World → Prop where
  | nil : Ran h [] h
  | cons : Step h x → Ran (next h).2 xs u → Ran h (x :: xs) u

theorem Ran.growth (steps : Ran h xs u) : u.nodes.length = h.nodes.length + 2*xs.length := by
  induction steps with
  | nil => rfl
  | @cons h x xs u _ _ ih =>
    rw [ih,(allocated h).2,List.length_cons,Nat.mul_succ,← Nat.add_assoc,
      Nat.add_right_comm]

theorem Ran.frame (steps : Ran h xs u) (old : h.node i = some o) :
    u.node i = some o := by
  induction steps with
  | nil => exact old
  | cons _ _ ih => exact ih (Objects.Heap.allocate_preserves
      (Objects.Heap.allocate_preserves old _) _)

theorem Ran.append (a : Ran h xs t) (b : Ran t ys u) : Ran h (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons first _ ih => exact .cons first (ih b)

def check (xs : Program) := xs.all checkOne
def Verified (xs : Program) := ∃ u, Ran RegExpInvalid.initial xs u

theorem sequence (known : Extends h) (ok : check xs = true) : ∃ u, Ran h xs u ∧ Extends u := by
  unfold check at ok
  induction xs generalizing h with
  | nil => exact ⟨h,.nil,known⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,run,later⟩ := ih (preserved known) rest
    exact ⟨u,.cons (step known first) run,later⟩

theorem verified (ok : check xs = true) : Verified xs := by
  obtain ⟨u,run,_⟩ := sequence start ok
  exact ⟨u,run⟩

end JsProof.Test262.RegExpIdentifierError
