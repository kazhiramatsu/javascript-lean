import Test262IteratorRegrowConsume

/-!
Thread one physical backing block through the command sequence.
A complete write loop may only touch a view covering the entire live
extent. All observations use that same backing block until the next
successful resize or rewrite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorRegrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open IteratorResize (Buffer Image Fill written extent Region Site Name Row Final
  Trace Plan HeapState layout owner method iterator heap)


def step (p : Program) (s : Buffer) : Command → Option Buffer
  | .resize n => if n ≤ 8 then some (s.after n) else none
  | .fill n => if n = s.size ∧ n ≤ 6 then some (written n) else none
  | .make _ => some s
  | .raise x => if failed p s x then some s else none
  | .compare x xs => if compare p s x xs then some s else none

inductive Transition (p : Program) (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Command → Buffer → Block → Prop where
  | resize : Resizable.Resize 0 b (n*e.bytes) true (true,c) →
      Transition p e le s b (.resize n) (s.after n) c
  | fill : n = s.size → Fill e le n n b.data mem →
      Transition p e le s b (.fill n) (written n) (extent e n mem)
  | make : Started p.kind → Transition p e le s b (.make x) s b
  | raise : Raised p e le b x → Transition p e le s b (.raise x) s b
  | compare : Collected p e le s b x xs → Transition p e le s b (.compare x xs) s b

def execute (p : Program) : List Command → Buffer → Option Buffer
  | [],s => some s
  | action :: more,s => do execute p more (← step p s action)

inductive Steps (p : Program) (e : Element) (le : Bool) :
    List Command → Buffer → Block → Buffer → Block → Prop where
  | done : Steps p e le [] s b s b
  | more : Transition p e le s b action t c → Steps p e le rest t c z last →
      Steps p e le (action :: rest) s b z last

variable {p : Program} {e : Element} {le : Bool} {s t z : Buffer} {b : Block}

theorem transition {cmd : Command} (image : Image e le s b) (ok : step p s cmd = some t) :
    ∃ c, Transition p e le s b cmd t c ∧ Image e le t c := by
  cases cmd with
  | resize n =>
    rw [step] at ok
    split at ok
    next small =>
      cases ok
      obtain ⟨_,effect,after⟩ := image.change small
      exact ⟨_,.resize effect,after⟩
    · cases ok
  | fill n =>
    rw [step] at ok
    split at ok
    next valid =>
      cases ok
      obtain ⟨_,writes⟩ := IteratorResize.fill e le valid.2 (Nat.le_refl _) b.data
      exact ⟨_,.fill valid.1 writes,writes.image valid.2⟩
    · cases ok
  | make =>
    cases ok
    exact ⟨_,.make (started _),image⟩
  | raise =>
    rw [step] at ok
    split at ok
    next bad => cases ok;exact ⟨_,.raise (raised image bad),image⟩
    · cases ok
  | compare =>
    rw [step] at ok
    split at ok
    next good => cases ok;exact ⟨_,.compare (collected image good),image⟩
    · cases ok

theorem steps {cmds : List Command} (image : Image e le s b)
    (ok : execute p cmds s = some z) :
    ∃ last, Steps p e le cmds s b z last ∧ Image e le z last := by
  induction cmds generalizing s b with
  | nil => cases ok;exact ⟨_,.done,image⟩
  | cons a rest ih =>
    obtain ⟨_,done,more⟩ := unpack ok
    obtain ⟨_,moved,current⟩ := transition image done
    obtain ⟨_,later,last⟩ := ih current more
    exact ⟨_,.more moved later,last⟩
end JsProof.Test262.IteratorRegrow
