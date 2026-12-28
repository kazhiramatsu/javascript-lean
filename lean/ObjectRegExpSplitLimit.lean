import ObjectRegExpSplitStart
import ObjectRegExpMatchAll

/-! ECMA-262 (2025) §§7.1.7 and 22.2.6.14 steps 11–13.
Allocation follows construction and precedes limit conversion. A
conversion failure carries the post-construction, post-allocation
heap. The length of a successful result is limited by ToUint32. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpMatchAll (Matcher)
open RegExpMatches (allocate)
open Values (Text Number)
open Outcome (after Follows)

structure Ops (S : Type) where
  realm : RegExpMatchAll.Ops S
  exec : Matcher → RegExpExec.Ops S
  prototype : ObjectId
  iterations : Text → Nat
  capacity : Nat

def uint (n : Number) :=
  match ArraySearch.truncate n with
  | .natural k => k % 4294967296
  | .negative k => (4294967296 - ((k+1) % 4294967296)) % 4294967296
  | _ => 0

theorem unsigned (n : Number) : uint n ≤ Arrays.maxLength := by
  apply Nat.le_of_lt_succ
  change uint n < 4294967296
  unfold uint
  cases ArraySearch.truncate n with
  | natural | negative => exact Nat.mod_lt _ (by decide)
  | _ => decide

theorem small_uint (small : k ≤ Arrays.maxLength) : uint (.ofNat k) = k := by
  have fits : k ≤ 2^53 := Nat.le_trans small (by decide)
  rw [uint,ArraySearch.trunc_nat fits]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le small)

variable {S : Type} {ops : Ops S} {h : Heap S} {m : Matcher} {lim : Value}
  {s flags : Text} {array : ObjectId}

def full (flags : Text) := flags.contains 117 || flags.contains 118

def request (ops : Ops S) (s flags : Text) (m : Matcher) (array limit : Nat) : Request :=
  ⟨s,full flags,m.id,array,limit,ops.capacity⟩

def restrict (ops : Ops S) (s flags : Text) (m : Matcher) (array : Nat) (lim : Value) (h : Heap S) :=
  if lim = .undef then
    start (ops.exec m) (request ops s flags m array Arrays.maxLength) (ops.iterations s) h
  else after (Strings.toNumber ops.realm.strings h lim) fun n =>
    start (ops.exec m) (request ops s flags m array (uint n)) (ops.iterations s)

def Restricted (ops : Ops S) (s flags : Text) (m : Matcher) (array : Nat) (lim : Value)
    (h : Heap S) (out : Outcome S Value) :=
  if lim = .undef then
    Started (ops.exec m) (request ops s flags m array Arrays.maxLength) (ops.iterations s) h out
  else Follows (Strings.Coerced ops.realm.strings h lim .number ops.realm.strings.codec.asNumber)
    (fun n => Started (ops.exec m) (request ops s flags m array (uint n)) (ops.iterations s)) out

theorem restrict_iff :
    restrict ops s flags m array lim h = some out ↔ Restricted ops s flags m array lim h out := by
  rw [restrict,Restricted]
  split
  · exact start_iff
  · exact Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => start_iff

def collect (ops : Ops S) (s flags : Text) (lim : Value) (m : Matcher) (h : Heap S) :=
  let (i,t) := allocate ops.prototype h
  restrict ops s flags m i lim t

def Collected (ops : Ops S) (s flags : Text) (lim : Value) (m : Matcher) (h : Heap S)
    (out : Outcome S Value) :=
  ∃ i t, allocate ops.prototype h = (i,t) ∧ h.node i = none ∧
    t.node i = some (Arrays.build (some ops.prototype) 0 []) ∧ Restricted ops s flags m i lim t out

theorem collect_iff :
    collect ops s flags lim m h = some out ↔ Collected ops s flags lim m h out := by
  constructor
  · intro hit
    exact ⟨_,_,rfl,h.allocate_fresh (Arrays.build (some ops.prototype) 0 []),
      (RegExpMatches.fresh _ h).1,restrict_iff.mp hit⟩
  · rintro ⟨i,t,alloc,_,_,got⟩
    rw [collect,alloc]
    exact restrict_iff.mpr got

theorem failed_limit (whereAllocated : allocate ops.prototype h = (array,t)) (given : lim ≠ .undef)
    (error : Strings.toNumber ops.realm.strings t lim = some (.throwValue e,u)) (s flags : Text)
    (m : Matcher) : collect ops s flags lim m h = some (.throwValue e,u) := by
  rw [collect,whereAllocated]
  apply restrict_iff.mpr
  rw [Restricted,ite_eq_right given]
  exact .thrown (Strings.coerce_iff.mp error)

end JsProof.Objects.RegExpSplit
