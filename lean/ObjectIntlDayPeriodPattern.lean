import ObjectIntlOptions
import Test262Reflexivity

/-!
Locale data for English flexible day periods. The lengths of all
periods are arbitrary positive counts of observed whole hours. Night
may also extend across midnight into the next day. No particular
dawn or dusk is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open Values (Text)
open Options (ascii)

inductive Width where
  | long | short | narrow
  deriving Lean.ToExpr, Repr, DecidableEq

def Width.name : Width → String
  | .long => "long"
  | .short => "short"
  | .narrow => "narrow"

def morning := ascii "in the morning"
def noon (w : Width) := ascii (if w = .narrow then "n" else "noon")
def afternoon := ascii "in the afternoon"
def evening := ascii "in the evening"
def night := ascii "at night"

def names (w : Width) := [morning,noon w,afternoon,evening,night]

structure Durations where
  beforeDawn : Nat
  early : Nat
  middle : Nat
  late : Nat
  sunset : Nat
  dark : Nat
  deriving Lean.ToExpr, Repr

def block (x : Text) (n : Nat) (tail : List Text) :=
  List.replicate (n+1) x ++ tail

def timeline (w : Width) (r : Durations) : List Text :=
  List.replicate r.beforeDawn night ++
    block morning r.early (
    block (noon w) r.middle (
    block afternoon r.late (
    block evening r.sunset (
    block night r.dark []))))

def Durations.count (r : Durations) :=
  r.beforeDawn + ((r.early+1) + ((r.middle+1) + ((r.late+1) + ((r.sunset+1) + ((r.dark+1)+0)))))

theorem length (w r) : (timeline w r).length = Durations.count r := by
  unfold timeline block Durations.count
  repeat first | rw [List.length_append] | rw [List.length_replicate]
  rfl

theorem block_mem {v x n rest} :
    v ∈ block x n rest ↔ v = x ∨ v ∈ rest := by
  rw [block,List.mem_append,List.mem_replicate]
  exact or_congr (and_iff_right (Nat.succ_ne_zero n)) Iff.rfl

theorem contains (w r v) : v ∈ timeline w r ↔ v ∈ names w := by
  rw [timeline,List.mem_append,List.mem_replicate,block_mem,block_mem,block_mem,
    block_mem,block_mem,names,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons]
  exact ⟨fun h => h.elim
    (fun a => .inr (.inr (.inr (.inr (.inl a.2))))) id,Or.inr⟩

def edges (w : Width) : List (Text × Text) :=
  [(night,morning),(morning,noon w),(noon w,afternoon),(afternoon,evening),(evening,night)]

def changes (prev : Text) : List Text → List (Text × Text)
  | [] => []
  | y::ys => if y = prev then changes y ys else (prev,y)::changes y ys

theorem same (x : Text) (n : Nat) (rest : List Text) :
    changes x (List.replicate n x ++ rest) = changes x rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,changes,ite_eq_left rfl,ih]

theorem crossing {x y : Text} (n : Nat) (rest : List Text) (diff : y ≠ x) :
    changes x (block y n rest) = (x,y)::changes y rest := by
  rw [block,List.replicate_succ,List.cons_append,changes,ite_eq_right diff,same]

theorem transitions (w r) : changes night (timeline w r) = edges w := by
  have a : noon w ≠ morning := by cases w <;> decide
  have b : afternoon ≠ noon w := by cases w <;> decide
  rw [timeline,same,crossing _ _ (by decide : morning ≠ night),crossing _ _ a,
    crossing _ _ b,crossing _ _ (by decide : evening ≠ afternoon),
    crossing _ _ (by decide : night ≠ evening)]
  rfl

end JsProof.Objects.Intl.DayPeriod
