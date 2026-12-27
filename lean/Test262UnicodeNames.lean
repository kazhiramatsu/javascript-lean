import Test262UnicodeRuns
import TextValue

/-!
IdentifierName spellings in this fragment use either one non-ASCII
ID_Start, or an underscore and non-ASCII ID_Continue characters.
These words cannot be a ReservedWord, eval, arguments, or constructor.
A decoded identifier uses the exact UTF-16 units, with no normalization.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode
open Values

def table (part : Bool) := if part then idContinue else idStart

def start (cp : Nat) : Bool := cp == 36 || cp == 95 || idStart.contains cp
def follow (cp : Nat) : Bool :=
  cp == 36 || cp == 0x200c || cp == 0x200d || idContinue.contains cp

def units : List Nat → Text
  | [] => []
  | n :: ns => Text.encode n ++ units ns

def names (part : Bool) (ns : List Nat) : List Text :=
  if part then [95 :: units ns] else ns.map Text.encode

/-- All reserved names and restricted bindings have an ASCII letter as
    their first code point. Keep the stronger exclusion in this fragment. -/
def Permitted (name : Text) : Prop :=
  name.Representable ∧ ∃ n ns, start n = true ∧ (n = 95 ∨ 128 ≤ n) ∧ scalar n ∧
    (∀ m ∈ ns, scalar m ∧ follow m = true) ∧ name = units (n::ns)

variable {bound n : Nat} {t : Ranges} {ns : List Nat}

theorem scalar.encode_eq {m : Nat} (a : scalar n) (b : scalar m)
    (same : Text.encode n = Text.encode m) : n = m := by
  have dec := Text.codePointAt_encode (cp := n) (Nat.lt_succ_of_le a.1)
  rw [same,Text.codePointAt_encode (cp := m) (Nat.lt_succ_of_le b.1)] at dec
  exact Option.some.inj dec.symm

private theorem encoded_member {name : Text} (hit : name ∈ ns.map Text.encode) :
    ∃ k ∈ ns, Text.encode k = name := by
  induction ns with
  | nil => cases hit
  | cons x xs ih =>
    cases hit with
    | head => exact ⟨x,.head _,rfl⟩
    | tail _ rest =>
      obtain ⟨k,mem,e⟩ := ih rest
      exact ⟨k,.tail _ mem,e⟩

theorem Ordered.distinct (h : Ordered t bound ns) : (ns.map Text.encode).Nodup := by
  induction h with
  | nil => exact .nil
  | @cons i m ms _ valid _ tail ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro dup
    obtain ⟨k,mem,e⟩ := encoded_member dup
    obtain ⟨lt,hk,_⟩ := tail.member mem
    have eq := hk.encode_eq valid e
    exact (Nat.ne_of_lt lt) eq.symm

private theorem width (cp : Nat) : (Text.encode cp).length ≤ 2 := by
  unfold Text.encode
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem Ordered.width (h : Ordered t bound ns) :
    (units ns).Valid ∧ (units ns).length + bound * 2 ≤ 0x110000 * 2 ∨ ns = [] := by
  induction h with
  | nil => exact .inr rfl
  | @cons lo m ms atLeast valid _ tail ih =>
    left
    have rest : (units ms).Valid ∧ (units ms).length + (m+1) * 2 ≤ 0x110000 * 2 := by
      cases ih with
      | inl pair => exact pair
      | inr empty =>
        rw [empty]
        exact ⟨(fun _ mem => nomatch mem), by rw [units,List.length_nil,Nat.zero_add]; exact Nat.mul_le_mul_right 2 (Nat.succ_le_succ valid.1)⟩
    rw [units,List.length_append]
    refine ⟨Text.valid_append.mpr ⟨Text.encode_valid (Nat.lt_succ_of_le valid.1),rest.1⟩,?_⟩
    have w := Unicode.width m
    rw [Nat.add_comm (Text.encode m).length, Nat.add_assoc, Nat.add_comm (Text.encode m).length]
    apply Nat.le_trans _ rest.2
    apply Nat.add_le_add_left
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right 2 atLeast) w

private theorem rightTrue {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a <;> exact (by first | exact h | rfl)

theorem Ordered.names (part : Bool) (h : Ordered (table part) 128 ns) :
    (Unicode.names part ns).Nodup ∧ ∀ word ∈ Unicode.names part ns, Permitted word := by
  cases part
  · refine ⟨h.distinct, ?_⟩
    intro word inList
    obtain ⟨cp,mem,rfl⟩ := encoded_member inList
    obtain ⟨lo,valid,ok⟩ := h.member mem
    have w : (Text.encode cp).Representable :=
      ⟨Text.encode_valid (Nat.lt_succ_of_le valid.1),Nat.le_trans (Unicode.width cp) (by decide)⟩
    refine ⟨w,cp,[],?_,.inr lo,valid,(fun _ no => nomatch no),?_⟩
    · exact rightTrue ok
    · rw [units,units,List.append_nil]
  · refine ⟨List.Pairwise.cons (fun _ no => nomatch no) .nil,?_⟩
    intro word mem
    obtain rfl := List.mem_singleton.mp mem
    have b : (units ns).Valid ∧ (units ns).length ≤ 0x110000 * 2 := by
      cases h.width with
      | inl pair => exact ⟨pair.1,Nat.le_trans (Nat.le_add_right ..) pair.2⟩
      | inr empty =>
        rw [empty]
        exact ⟨(fun _ no => nomatch no),Nat.zero_le _⟩
    have u : Text.Valid ([95] ++ units ns) :=
      Text.valid_append.mpr ⟨Text.valid_singleton.mpr (by decide),b.1⟩
    refine ⟨⟨u,Nat.le_trans (Nat.succ_le_succ b.2) (by decide)⟩,95,ns,rfl,.inl rfl,
      ⟨by decide,.inl (by decide)⟩,?_,rfl⟩
    intro cp inList
    have info := h.member inList
    exact ⟨info.2.1,rightTrue info.2.2⟩

end JsProof.Test262.Unicode
