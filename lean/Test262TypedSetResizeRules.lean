import Test262TypedSetResizeProxy
import Test262TypedSetResizeLive

/-!
The shared Transfer machine emits primitive operations. This
instantiation services get from an exotic Proxy, put via the live
canonical-index implementation, and leaves typed-to-typed copy
unsupported. Every observable action is related to the frame that
requested it and the frame obtained from its continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent span written Fill)
open IteratorResizeCallback (cells)
open KeyedTable.Read (take text Reader)
open IteratorResize.Read (nat width loop)
open IteratorResizeCallback.Read (items compare)
open Assign (lengthKey indexKey)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion)
open DataViews (Bytes zeros)
open TypedArrays (SetRead)
open TypedArrays.Transfer (Phase Status Frame Context Ops Info)
open TypedArrays.Transfer (action Action choose branded inspect)
open TypedArrays.Species (big)
open ArraySearch (toLength truncate)

def context : Context := ⟨.object owner,.object 1,.undef⟩

def slots (r : Region) (e : Element) : TypedArrays.Slots :=
  fun i => if i = owner then some (r.view e) else none

def number (h : Heap State) (x : V) : Option (Outcome State Number) := do
  let .primitive d := x | none
  let .normal (.number n) ← TypedArrayWrite.scalar false d | none
  return (.normal n,h)

def box (h : Heap State) : V → Option (Outcome State Nat)
  | .object i => some (.normal i,h)
  | _ => none

-- action uses has and info during dispatch. Get and Put are interpreted
-- by Performs below, instead of the ordinary-object invoker.
def ops (r : Region) (e : Element) : Ops State where
  has := branded (slots r e)
  info h := inspect (slots r e) (fun id => if id = 0 then .live h.extra.block.size else .detached)
  calls := calls
  toNumber := number
  box := box
  put _ _ _ _ := none
  copy _ _ _ _ _ := none

def issue (p : Call) (e : Element) (b : Block) (n : Nat) :=
  action context (ops p.region e) (heap b n)

inductive Performs (p : Call) (e : Element) (le : Bool) (b : Block) (n : Nat) :
    Action → Block → Nat → Frame → Prop where
  | jump : Performs p e le b n (.jump q) b n q
  | convert : number (heap b n) x = some (.normal v,heap b n) →
      Performs p e le b n (.perform (.number x) site cont) b n (cont v)
  | object : box (heap b n) x = some (.normal i,heap b n) →
      Performs p e le b n (.perform (.box x) site cont) b n (cont i)
  | get : readProxy p e b n k = some (.normal x,heap t m) →
      Changed p e (if k = lengthKey then none else some (n+1)) b t →
      Performs p e le b n (.perform (.get 1 k) site cont) t m (cont x)
  | put : Stored p.region e le i x b t →
      Performs p e le b n (.perform (.put owner i (.primitive x)) site cont) t n (cont ())

inductive Runs (p : Call) (e : Element) (le : Bool) :
    Block → Nat → Frame → Block → Nat → Phase → Status → Prop where
  | stop : Runs p e le b n (.stop phase result) b n phase result
  | next : Performs p e le b n (issue p e b n f) t m q →
      Runs p e le t m q z j phase result → Runs p e le b n f z j phase result

theorem info (r : Region) (e : Element) (b : Block) (n : Nat) :
    (ops r e).info (heap b n) owner =
      ((r.record e b).length.map fun k => Info.mk k (big e)) := by
  change inspect (slots r e) _ owner = _
  rw [inspect,slots,ite_eq_left rfl]
  cases ok : (r.record e b).length
  · change (r.record e b).length.bind _ = _
    rw [ok];rfl
  · change (r.record e b).length.bind _ = _
    rw [ok];rfl

theorem target (p : Call) (e : Element) (b : Block) {m : Nat}
    (measure : (p.region.record e b).length = some m) :
    issue p e b 0 (.target owner (some 0)) =
    .jump (.source owner ⟨m,big e⟩ (some 0)) := by
  rw [issue,action,info,measure];rfl

theorem range (p : Call) (e : Element) (b : Block) (lim : Info) (small : p.count ≤ 8) :
    issue p e b 0 (.length owner lim (some 0) 1 (num p.count)) =
      .perform (.number (num p.count)) .length (fun x =>
        .range owner lim (some 0) (.ordinary 1) (toLength (truncate x))) ∧
    toLength (truncate (.ofNat p.count)) = p.count :=
  ⟨rfl,ArraySearch.length_nat (Nat.le_trans small (by decide))⟩

variable {p : Call} {e : Element} {le : Bool} {b t z : Block}
  {m j : Nat} {phase : Phase} {result : Status}

theorem start (measure : (p.region.record e b).length = some m) (small : p.count ≤ 8)
    (get : readProxy p e b 0 lengthKey = some (.normal (num p.count),heap t 0))
    (change : Changed p e none b t)
    (tail : Runs p e le t 0 (choose owner ⟨m,big e⟩ (some 0) (.ordinary 1) p.count)
      z j phase result) : Runs p e le b 0 .start z j phase result := by
  refine .next (q:=.offset owner) .jump ?_
  refine .next (q:=.target owner (some 0)) (.convert (v:=.nan) rfl) ?_
  refine .next (t:=b) (m:=0) (q:=.source owner ⟨m,big e⟩ (some 0)) ?_ ?_
  · rw [target p e b measure];exact .jump
  refine .next (q:=.getLength owner ⟨m,big e⟩ (some 0) 1) (.object (i:=1) rfl) ?_
  refine .next (q:=.length owner ⟨m,big e⟩ (some 0) 1 (num p.count)) (.get get change) ?_
  refine .next (t:=t) (m:=0) (q:=.range owner ⟨m,big e⟩ (some 0) (.ordinary 1) p.count) ?_ (.next .jump tail)
  have value := range p e t ⟨m,big e⟩ small
  rw [value.1]
  have convert := Performs.convert (p:=p) (e:=e) (le:=le) (b:=t) (n:=0) (x:=num p.count)
    (site:=.length) (cont:=fun x =>
      .range owner ⟨m,big e⟩ (some 0) (.ordinary 1) (toLength (truncate x)))
    (v:=.ofNat p.count) rfl
  rw [value.2] at convert
  exact convert
end JsProof.Test262.TypedSetResize
