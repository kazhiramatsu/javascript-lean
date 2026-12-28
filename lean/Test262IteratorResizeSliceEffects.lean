import Test262IteratorResizeSliceReadback

/-!
Each assertion starts with the heap returned by its predecessor. Master
images witness both byte orders. The fresh observation of the original
length and the post-conversion probes use different byte snapshots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)

def Case.step (c : Case) (big : Bool) (s : Buffer) (h : Memory) (q : Query) :
    Option Memory := do
  guard (linked h)
  let (dest,t) ← (c.input s).copy big h q.args
  guard (compareValues t dest q.want)
  return t

structure Step (c : Case) (e : Element) (le : Bool) (s : Buffer) (h : Memory) (b : Block)
    (q : Query) (t : Memory) (after : Block) : Prop where
  original : Image e le s b
  length : ((c.input s).ops (format e).big).base.get (reset h) owner lengthKey =
      some (.normal (ArrayFrom.index ((c.region.record e b).length.getD 0)),reset h)
  converted : Converted c.edit h
  order : Captured c e s h b q
  index : DataViews.toIndex (.ofNat (c.edit.size*e.bytes)) = .ok (c.edit.size*e.bytes)
  resized : Resizable.Resize 0 b (c.edit.size*e.bytes) true (true,after)
  retained : Image e le (s.after c.edit.size) after
  reads : ∀ u : Memory, u.extra.resized = true → ∀ k, k < Arrays.maxLength →
    ArrayEdit.probe ((c.input s).ops (format e).big) u owner k =
      some (.normal (concrete c.region e le after k),u)
  result : ∃ i, (c.input s).Copied (format e).big h q.args i t ∧ Equal t i q.want

section One
variable {c : Case} {s : Buffer} {h t : Memory} {b : Block} {e : Element} {le : Bool} {q : Query}

theorem index {n : Nat} (small : n ≤ 8) (e : Element) :
    DataViews.toIndex (.ofNat (n*e.bytes)) = .ok (n*e.bytes) :=
  DataViews.index_natural (Nat.le_trans (Nat.mul_le_mul_right e.bytes small)
    (by cases e <;> decide))

theorem stepped (image : Image e le s b) (fits : c.edit.size ≤ 8)
    (ok : c.step (format e).big s h q = some t) :
    ∃ after, Step c e le s h b q t after := by
  obtain ⟨_,hook,ok⟩ := unpack ok
  obtain ⟨⟨i,u⟩,run,ok⟩ := unpack ok
  obtain ⟨_,expect,ok⟩ := unpack ok
  cases ok
  have got := connected (guarded hook) c.edit
  obtain ⟨after,resized,retained⟩ := image.change fits
  refine ⟨after,image,length (a:=c.input s) image h,got,captured image got q,index fits e,
    resized,retained,?_,⟨i,executed run,compared (guarded expect)⟩⟩
  intro u now k small
  apply probe (a:=c.input s) (le:=le) _ small
  rw [Plan.atState,now,ite_eq_left rfl]
  exact retained

end One

def Case.checkAll (c : Case) (big : Bool) (s : Buffer) (h : Memory) : List Query → Bool
  | [] => decide (s.size = c.finalSize)
  | q::rest =>
    match c.step big s h q with
    | none => false
    | some t => c.checkAll big (s.after c.edit.size) t rest

inductive Steps (c : Case) (e : Element) (le : Bool) :
    Buffer → Memory → Block → List Query → Prop where
  | done : b.size = c.finalSize * e.bytes → Steps c e le s h b []
  | call : Step c e le s h b q t after →
      Steps c e le (s.after c.edit.size) t after rest → Steps c e le s h b (q::rest)

theorem steps {c : Case} {s : Buffer} {h : Memory} {b : Block} {e : Element} {le : Bool} {qs} (image : Image e le s b) (fits : c.edit.size ≤ 8)
    (ok : c.checkAll (format e).big s h qs = true) :
    Steps c e le s h b qs := by
  induction qs generalizing s h b with
  | nil =>
    have size : s.size = c.finalSize := of_decide_eq_true ok
    exact .done (image.size.trans (congrArg (· * e.bytes) size))
  | cons q qs ih =>
    rw [Case.checkAll] at ok
    cases hit : c.step (format e).big s h q with
    | none => rw [hit] at ok;cases ok
    | some u =>
      rw [hit] at ok
      obtain ⟨after,done⟩ := stepped image fits hit
      exact .call done (ih done.retained ok)
end JsProof.Test262.IteratorResizeSlice
