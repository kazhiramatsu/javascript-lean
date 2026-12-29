import Test262TypedInputHooksMachine

/-!
Array iterators read an immutable dense pair. Conversion is delayed
until the list has been materialized. Array-like source reads instead
alternate with Set. A successful prefix always contains one exact value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooks
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedStaticGate.Id (arrayProto valueOf method list)
open Iteration.Indexed (Cursor)
open ArraySearch (limit)

theorem advanced {s : Shape} {h t : Memory} {id : ObjectId}
    (done : advance s h = (.normal (.object id),t)) :
    ∃ u, Iteration.Indexed.Step (Iteration.Indexed.plain TypedStaticValues.proto)
      ⟨h,cursor s h⟩ (id,u) ∧
      Iteration.Indexed.resume25 TypedStaticValues.proto ⟨h,cursor s h⟩ = some (id,u) ∧
      t = emit u.heap .advance := by
  rw [advance] at done
  dsimp only at done
  cases hit : Iteration.Indexed.next (Iteration.Indexed.plain TypedStaticValues.proto)
      ⟨h,cursor s h⟩ with
  | none => rw [hit] at done;cases done
  | some pair =>
    obtain ⟨_,u⟩ := pair
    rw [hit] at done
    cases done
    have step := Iteration.Indexed.step_iff.mp hit
    exact ⟨u,step,Iteration.Indexed.pure_step.mpr step,rfl⟩

def Provided (p : Program) (s : Shape) :=
  let i := if s = .like then src else primary s
  let h := initial p s
  ∀ fn : Calls State,
    Get fn h i lengthKey (.object i) h.nodes.length (.normal (num 2),h) ∧
    Get fn h i (indexKey 0) (.object i) h.nodes.length (.normal (.primitive p.first),h) ∧
    Get fn h i (indexKey 1) (.object i) h.nodes.length (.normal sample,h)

theorem provided (p : Program) (s : Shape) : Provided p s := by
  cases s <;> exact fun _ => ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem exact_first {n : Nat} (small : n < 10) (e : Element) :
    lane e (literal (TypedArrayWrite.isBig e) n) =
      some (literal (TypedArrayWrite.isBig e) n) := by
  obtain ⟨x,nan,encoded,decoded⟩ := ForOf.Resize.exact_at (ForOf.Resize.ten e) small
  rw [Nat.mod_eq_of_lt (Nat.lt_trans small (show 10 < 128 by decide))] at encoded
  have fit : ForOf.Resize.conversion e n =
      TypedArrayIndex.converted e (literal (TypedArrayWrite.isBig e) n) := by cases e <;> rfl
  have value : ForOf.Resize.scalar e n = literal (TypedArrayWrite.isBig e) n := by cases e <;> rfl
  rw [fit] at encoded
  rw [value] at decoded
  refine TypedColumn.lane_iff.mpr (.primitive ?_ encoded decoded)
  cases TypedArrayWrite.isBig e <;> rfl

def counts (hooks : Hooks) (log : List Event) :=
  let count := fun (which : Event) => (log.filter fun e => decide (e = which)).length
  match hooks with
  | .exotic _ => [count .exotic,count .valueOf]
  | .ordinary _ => [count .valueOf,count .toString]
  | .direct => [count .valueOf]

def before : Shape → List Event
  | .like => []
  | _ => [.openIt,.advance,.advance,.advance]

def location (p : Program) (s : Shape) : Place :=
  let id := (initial p s).nodes.length
  ⟨id,id+1+(if s = .like then 0 else 3),2⟩

abbrev Checked (p : Program) (s : Shape) (out : End State) :=
  out.phase = .put ∧ out.heap.extra.bad = false ∧ out.heap.extra.place = some (location p s) ∧
  out.heap.extra.raw = [p.first] ∧ out.heap.extra.log = before s ++ events p.hooks ∧
  counts p.hooks out.heap.extra.log = p.counts

def check (p : Program) (s : Shape) : Bool :=
  match ready p s with
  | none => false
  | some h =>
    match evaluate (ops p.big (call p.hooks s)) .int8 request 18 h with
    | none => false
    | some out => decide (Checked p s out) && raised p.testError out

structure Script (p : Program) (s : Shape) (e : Element) (h : Memory) (out : End State) :
    Prop where
  sampleCreated : TypedCtorProto.NewSource .int8 1
  ordinaryKeys : Installed (call p.hooks s) (initial p s) (keys p.hooks) h
  argument : Provided p s
  source : Arrays.literal (some arrayProto) [some (.primitive p.first),some sample] = some (data p)
  action : Constructs (ops p.big (call p.hooks s)) e request h out
  only : ∀ other, Constructs (ops p.big (call p.hooks s)) e request h other → other = out
  trace : Checked p s out
  reason : Raised p.testError out
  image : Stored (location p s) e out.heap.extra.raw [p.first]

theorem checked {p : Program} {e : Element} {s : Shape} (small : p.earlier < 10)
    (kind : TypedArrayWrite.isBig e = p.big) (ok : check p s = true) :
    ∃ h out, Script p s e h out := by
  rw [check] at ok
  cases built : ready p s <;> rw [built] at ok
  · cases ok
  rename_i h
  dsimp only at ok
  cases ran : evaluate (ops p.big (call p.hooks s)) .int8 request 18 h <;> rw [ran] at ok
  · cases ok
  rename_i out
  obtain ⟨control,threw⟩ := Bool.and_eq_true_iff.mp ok
  have done : Checked p s out := of_decide_eq_true control
  have execution := (compatible _ _ _ e).construction (TypedArrays.ObjectInput.evaluated ran)
  refine ⟨h,out,TypedCtorProto.source_ready _ _,installed built,provided _ _,rfl,
    execution,fun _ other => other.unique execution,done,caught threw,?_⟩
  rw [done.2.2.2.1]
  refine stored (show (location p s).count ≤ 10 from by exact (show 2 ≤ 10 by decide))
    (show 1 ≤ 2 by decide) ?_
  have exactOne := exact_first small e
  rw [kind] at exactOne
  exact TypedColumn.normalize_iff.mpr (.cons (TypedColumn.lane_iff.mp exactOne) .nil)
end JsProof.Test262.TypedInputHooks
