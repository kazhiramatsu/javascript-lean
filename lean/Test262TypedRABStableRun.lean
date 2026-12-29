import Test262TypedRABStableSyntax
import Test262TypedCallbackImage

/-!
ECMA-262 (2025) §23.2.3. Typed callback methods validate before
invoking a callback. Distinguish a live zero-length view from a view
which would report length zero to borrowed Array methods but here throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory initial emitted atIndex callbackId)
open ArrayCallback (Method Invocation Trail)
open TypedArrays.Callback (Plan Traversal)
open IteratorStable (Context Engine Module Action Part Grammar Expected Handler)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open TypedRABCallback (validated)
open IteratorResizeCallback (projected concrete)
open TypedArrays.Callback (checked visited)
open IteratorStable (distinct distinct_nodup Executed executes)

structure Completed (q : Query) (v : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (n : Nat) (out : Trail State) : Prop where
  live : (q.view v).length s.size = some n
  accepted : validated ((q.view v).record e b) = .normal ((q.view v).record e b)
  calls : let p := q.plan v s (format e).big n
          Traversal p initial p.loop.begin 0 out
  reads : ∀ event, event ∈ out.events →
    let p := q.plan v s (format e).big n
    ∃ i progress x, i < n ∧ concrete (q.view v) e le b i = some x ∧
      event = p.event progress i x
  limit : out.events.length ≤ n
  post : ∃ x, out.result = .normal x ∧ q.call.expected.Verified q.call.method out.heap x

inductive Observed (q : Query) (v : Views) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) : Prop
  | rejected (raises : q.raises = true) (outside : s.size < (q.view v).endPos)
      (validation : validated ((q.view v).record e b) = .typeError)
  | returned (normal : q.raises = false) {n out} (run : Completed q v s e le b n out)

structure Inspected (ctx : Context) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (q : Query) : Prop where
  image : Image e le s b
  declared : q.call.fn ∈ ctx.functions
  mode : q.call.isArray = ctx.array
  method : supported q.call.method = true
  inherited : let r := q.view ctx.views
              TypedCallback.Inherited ⟨e,r.offset*e.bytes,r.count⟩ q.call.method
  execution : Observed q ctx.views s e le b

variable {q : Query} {v : Views} {s : Buffer} {b : Block} {e : Element}
  {le : Bool} {c : Context} {n : Nat} {r : Region}

theorem invalid (image : Image e le s b) (bad : r.length s.size = none) :
    s.size < r.endPos ∧ validated (r.record e b) = .typeError := by
  have outside : ¬ r.endPos ≤ s.size := by
    intro hit
    rw [Region.length,ite_eq_left hit] at bad
    cases bad
  refine ⟨Nat.lt_of_not_le outside,?_⟩
  let w := r.record e b
  have lost : w.outOfBounds = true := by
    cases status : w.outOfBounds with
    | true => rfl
    | false => exact False.elim (outside ((IteratorResize.bounds image).mp status))
  have own : TypedSpeciesDefault.expose w w.id = some w.view := by
    rw [TypedSpeciesDefault.expose,ite_eq_left rfl]
  exact TypedArrays.rejected_iff.mpr (.inr ⟨w.id,w.view,
    TypedArrays.read_iff.mpr ⟨rfl,own⟩,lost⟩)

theorem completed (image : Image e le s b) (size : (q.view v).length s.size = some n)
    (ok : ((q.plan v s (format e).big n).run initial).any q.call.post = true) :
    ∃ t, Completed q v s e le b n t := by
  let p := q.plan v s (format e).big n
  have bound : p.length ≤ Arrays.maxLength :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (IteratorResize.room size))
      (Nat.le_trans image.bound (by decide))
  change (p.run initial).any q.call.post = true at ok
  cases run : p.run initial with
  | none => rw [run] at ok;cases ok
  | some t =>
    rw [run] at ok
    change q.call.post t = true at ok
    obtain ⟨calls,limit⟩ := checked bound run
    have len : ((q.view v).record e b).length = some n :=
      Eq.trans (IteratorResize.measured image) size
    refine ⟨t,size,TypedSpeciesDefault.valid_result len,calls,?_,limit,?_⟩
    · intro event mem
      obtain ⟨h,pos,progress,x,lt,got,eq⟩ := visited calls mem
      exact ⟨p.index pos,progress,x,TypedArrays.Callback.in_bounds (q:=p) lt,
        Eq.trans (projected image _ _) got,eq⟩
    · rw [IteratorStable.Query.post] at ok
      cases result : t.result with
      | typeError | throwValue => rw [result] at ok;cases ok
      | normal x =>
        rw [result] at ok
        exact ⟨x,rfl,Expected.verified ok⟩

theorem observed (image : Image e le s b) (ok : q.accept c s (format e).big = true) :
    Observed q c.views s e le b := by
  rw [Query.accept] at ok
  cases len : q.number c.views s with
  | none =>
    rw [len] at ok
    obtain ⟨outside,bad⟩ := invalid (r:=q.view c.views) image len
    exact .rejected ok outside bad
  | some n =>
    rw [len] at ok
    obtain ⟨normal,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,ran⟩ := completed (q:=q) (v:=c.views) image len done
    rw [Bool.not_eq_true'] at normal
    exact .returned normal ran

theorem inspected (image : Image e le s b) (ok : test c s q = true) :
    Inspected c e le s b q := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨scope,numeric⟩,big⟩ := ok
  obtain ⟨mode,mem,method⟩ := established scope
  have success : q.accept c s (format e).big = true := by
    cases (format e).big
    · exact numeric
    · exact big
  exact ⟨image,mem,mode,method,TypedCallback.lookup _ _,observed image success⟩

def engine (c : Context) : Engine Query := ⟨test c,Inspected c,fun image ok => inspected image ok⟩

def context (a : Bool) (p : Script) : Context := ⟨a,p.setup.views,p.declarations⟩

def verify (a : Bool) (p : Script) := distinct p.declarations && p.passes (engine (context a p))

structure Passed (a : Bool) (p : Script) : Prop where
  unique : p.declarations.Nodup
  executed : Executed p (engine (context a p))

theorem sound {a : Bool} {p : Script} (ok : verify a p = true) : Passed a p := by
  obtain ⟨decls,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨distinct_nodup decls,executes rest⟩
end JsProof.Test262.TypedRABStable
