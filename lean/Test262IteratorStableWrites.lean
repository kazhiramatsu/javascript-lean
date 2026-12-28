import Test262IteratorStableGrammar

/-!
Finite numeric writes to a live length-tracking view. Every update
uses the codec for the current element and frames every disjoint byte
span, including still-live cells before or after a partial rewrite.
The old buffer cannot be reinterpreted after shrinking and regrowth.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)

def empty (n : Nat) : Buffer := ⟨n,fun _ => 0⟩

def setCell (s : Buffer) (i value : Nat) : Buffer :=
  ⟨s.size,fun k => if k = i then value else s.cell k⟩

def Rule.value (i : Nat) : Rule → Nat
  | .doubled => 2*i
  | .linear => i
  | .constant n => n

def Rule.valid (r : Rule) (size : Nat) : Nat → Nat → Bool
  | _,0 => true
  | i,n+1 => decide (i < size ∧ r.value i < 11) && r.valid size (i+1) n

def Rule.write (r : Rule) : Nat → Nat → Buffer → Buffer
  | _,0,s => s
  | i,n+1,s => r.write (i+1) n (setCell s i (r.value i))

def Write.size (w : Write) (s : Buffer) := w.count.getD s.size

def Mutation.valid (s : Buffer) : Mutation → Bool
  | .resize n => decide (n ≤ 8)
  | .fill w => w.rule.valid s.size w.start (w.size s)

def Mutation.apply (s : Buffer) : Mutation → Buffer
  | .resize n => s.after n
  | .fill w => w.rule.write w.start (w.size s) s

inductive Writes (e : Element) (le : Bool) (r : Rule) :
    Nat → Nat → Buffer → Block → Block → Prop where
  | done : Writes e le r i 0 s b b
  | put : SetRead (span e s.size) (format e) le i (conversion e (r.value i))
        (.primitive (scalar e (r.value i))) b.data contents →
      Writes e le r (i+1) n (setCell s i (r.value i)) (extent e s.size contents) last →
      Writes e le r i (n+1) s b last

inductive Changed (e : Element) (le : Bool) (s : Buffer) (b : Block) :
    Mutation → Block → Prop where
  | resize : Resizable.Resize 0 b (n*e.bytes) true (true,last) → Changed e le s b (.resize n) last
  | fill : Writes e le w.rule w.start (w.size s) s b last → Changed e le s b (.fill w) last

variable {e : Element} {le : Bool} {s : Buffer} {b : Block} {i j n v : Nat} {r : Rule}

theorem empty_image (e : Element) (le : Bool) (limit : n ≤ 8) :
    Image e le (empty n) (extent e n zeros) := by
  refine ⟨limit,rfl,rfl,?_⟩
  intro k _
  change (format e).decode (DataViews.pack (zeros 0) le (k*e.bytes) e.bytes) =
    .primitive (scalar e 0)
  rw [DataViews.pack_zero (bytes:=zeros) (fun _ => rfl),ForOf.Resize.zero]

theorem writeCell (image : Image e le s b) (bound : i < s.size) (small : v < 11) :
    ∃ bytes, SetRead (span e s.size) (format e) le i (conversion e v)
        (.primitive (scalar e v)) b.data bytes ∧
      Image e le (setCell s i v) (extent e s.size bytes) := by
  obtain ⟨word,nan,encoded,decoded⟩ := IteratorResize.small e small
  obtain ⟨bytes,write⟩ := (span e s.size).setRead le (TypedArrayResize.codec e).1
    bound encoded decoded b.data
  refine ⟨bytes,write,image.bound,rfl,rfl,?_⟩
  intro k valid
  change load _ _ _ _ = .primitive (scalar _ (if k = i then v else s.cell k))
  by_cases same : k = i
  · subst k
    have read := write.observed
    rw [Fixed.get,ite_eq_left (show i < (span e s.size).count from bound)] at read
    rw [ite_eq_left rfl]
    exact read
  · obtain ⟨_,_,_,effect,_⟩ := write.effect
    have keep := effect.framed (ForOf.Typed.apart (span e s.size) le (Ne.symm same))
    rw [ite_eq_right same,← image.atIndex _ valid]
    exact congrArg (format e).decode keep

theorem rewrite_cells (image : Image e le s b) (ok : r.valid s.size i n = true) :
    ∃ last, Writes e le r i n s b last ∧ Image e le (r.write i n s) last := by
  induction n generalizing i s b with
  | zero => exact ⟨b,.done,image⟩
  | succ n ih =>
    rw [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bytes,store,saved⟩ := writeCell image ok.1.1 ok.1.2
    obtain ⟨last,rest,final⟩ := ih saved (i:=i+1) ok.2
    exact ⟨last,.put store rest,final⟩

theorem change {m : Mutation} (image : Image e le s b) (ok : m.valid s = true) :
    ∃ last, Changed e le s b m last ∧ Image e le (m.apply s) last := by
  cases m with
  | resize n =>
    obtain ⟨last,resize,final⟩ := image.change (n:=n) (of_decide_eq_true ok)
    exact ⟨last,.resize resize,final⟩
  | fill w =>
    obtain ⟨last,writes,final⟩ := rewrite_cells (r:=w.rule) (i:=w.start) (n:=w.size s) image ok
    exact ⟨last,.fill writes,final⟩
end JsProof.Test262.IteratorStable
