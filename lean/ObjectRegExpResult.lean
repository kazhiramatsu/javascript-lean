import ObjectRegExpCaptures

/-! ECMA-262 (2025) §22.2.6.11 steps 15.a–j. These observations
happen after all exec results are collected. A result can be a user
object. Its length, index and matched text are not assumed consistent.
The capture budget rejects large counts without truncating them. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open RegExpExec (Ops)
open ArraySearch (Offset toLength truncate limit)
open Outcome (after Follows)
open Values (Number Text)

structure Material where
  matched : Text
  position : Nat
  captures : Captures
  groups : Value

def clamp (size : Nat) : Offset → Nat
  | .natural n => min n size
  | .posInfinity => size
  | _ => 0

theorem bounded (x : Offset) (size : Nat) : clamp size x ≤ size := by
  cases x with
  | natural => exact Nat.min_le_right _ _
  | posInfinity => exact Nat.le_refl _
  | _ => exact Nat.zero_le _

theorem exact_position (fits : n ≤ size) (small : size ≤ limit) :
    clamp size (truncate (.ofNat n)) = n := by
  have ok : n ≤ 2^53 := Nat.le_trans (Nat.le_trans fits small) (by decide)
  rw [ArraySearch.trunc_nat ok,clamp,Nat.min_eq_left fits]

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId} {k : Key}

def number (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) :=
  after (RegExpExec.get ops h i k) fun v u => Strings.toNumber ops.strings u v

def NumberRead (ops : Ops S) (h : Heap S) (i : ObjectId) (k : Key) :=
  Follows (RegExpExec.Read ops h i k)
    fun v u => Strings.Coerced ops.strings u v .number ops.strings.codec.asNumber

theorem number_iff : number ops h i k = some out ↔ NumberRead ops h i k out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ => Strings.coerce_iff

def captures (ops : Ops S) (budget : Nat) (h : Heap S) (i : ObjectId)
    (n : Nat) (matched : Text) (pos : Nat) : Option (Outcome S Material) :=
  if n ≤ budget then
    after (gatherCaptures ops i n 1 h) fun cs t =>
      after (RegExpExec.get ops t i RegExpUnit.groupsKey) fun groups u =>
        some (.normal ⟨matched,pos,cs,groups⟩,u)
  else none

def Details (ops : Ops S) (budget : Nat) (h : Heap S) (i : ObjectId)
    (n : Nat) (matched : Text) (pos : Nat) (out : Outcome S Material) :=
  n ≤ budget ∧ Follows (CapturesRead ops i n 1 h)
    (fun cs t => Follows (RegExpExec.Read ops t i RegExpUnit.groupsKey)
      (fun groups u result => (Completion.normal (Material.mk matched pos cs groups),u) = result)) out

theorem captures_iff :
    captures ops budget h i n s pos = some out ↔ Details ops budget h i n s pos out := by
  unfold captures Details
  split
  next yes =>
    rw [and_iff_right yes]
    exact Outcome.after_iff (fun _ => gatherCaptures_iff)
      fun _ _ => Outcome.after_iff (fun _ => RegExpExec.read_iff)
        fun _ _ => ⟨Option.some.inj,congrArg some⟩
  next no =>
    constructor
    · intro bad;cases bad
    · intro bad;exact False.elim (no bad.1)

theorem detail_count (done : Details ops budget h i n s pos (.normal m,t)) :
    m.captures.length = n ∧ m.matched = s ∧ m.position = pos := by
  cases done.2 with
  | normal all rest =>
    cases rest with
    | normal _ eq => cases eq;exact ⟨count all,rfl,rfl⟩

def extract (ops : Ops S) (budget size : Nat) (i : ObjectId) (h : Heap S) :=
  after (number ops h i Assign.lengthKey) fun len u =>
    after (RegExpExec.get ops u i RegExpExec.zeroKey) fun value t =>
      after (Strings.toText ops.strings t value) fun matched t =>
        after (number ops t i RegExpUnit.indexKey) fun idx t =>
          captures ops budget t i (toLength (truncate len) - 1) matched (clamp size (truncate idx))

def Extracted (ops : Ops S) (budget size : Nat) (i : ObjectId) (h : Heap S) :=
  Follows (NumberRead ops h i Assign.lengthKey) fun len u =>
    Follows (RegExpExec.Read ops u i RegExpExec.zeroKey) fun value t =>
      Follows (Strings.Coerced ops.strings t value .string ops.strings.codec.asText)
        fun matched t => Follows (NumberRead ops t i RegExpUnit.indexKey) fun idx t =>
          Details ops budget t i (toLength (truncate len) - 1) matched (clamp size (truncate idx))

theorem extract_iff : extract ops budget size i h = some out ↔
    Extracted ops budget size i h out :=
  Outcome.after_iff (fun _ => number_iff) fun _ _ =>
    Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
        Outcome.after_iff (fun _ => number_iff) fun _ _ => captures_iff

theorem ranges (done : Extracted ops budget size i h (.normal m,t)) :
    m.position ≤ size ∧ m.captures.length ≤ budget := by
  cases done with
  | normal _ matched =>
    cases matched with
    | normal _ text =>
      cases text with
      | normal _ pos =>
        cases pos with
        | normal _ detail =>
          obtain ⟨n,_,eq⟩ := detail_count detail
          rw [eq,n]
          exact ⟨bounded ..,detail.1⟩

end JsProof.Objects.RegExpReplace
