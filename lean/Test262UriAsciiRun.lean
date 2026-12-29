import Test262UriAsciiRoute

/-!
Script counters and native call counts differ because of continue. Every iteration constructs its actual String.fromCharCode argument. The decoder calls its formatter even on the skipped branch. The encoder formats only after uppercasing the encoded output.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriAscii
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape preserve hex)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call)
open NumericSpaces (Steps)

def Program.events (p : Program) (u : Nat) := decide (route p u = .convert)

def Decoded (m : Mode) (u : Nat) :=
  Call (decoder m) (escape u) (.normal [u])

def Encoded (m : Mode) (u : Nat) :=
  Call (encoder m) [u] (.normal (escape u)) ∧
  Strings.Casing.Direct .upper (escape u) (escape u)

theorem decoded (small : u < 128) (no : preserve m u = false) : Decoded m u := by
  have ok := UriCodec.byte m small
  rw [no] at ok
  have width := byte_direct (Nat.lt_trans small (by decide))
  exact UriSurrogates.decoded width.1 (make_one (Nat.lt_trans small (by decide))).valid
    (UriCodec.decode_iff.mp ok)

theorem encoded (small : u < 128) (no : UriEncode.plain m u = false) : Encoded m u := by
  have size : u < 65536 := Nat.lt_trans small (by decide)
  have good : UriEncode.ordinary u := .inl (Nat.lt_trans small (by decide))
  have upper := byte_direct (Nat.lt_trans small (by decide))
  refine ⟨UriSurrogates.encoded (make_one size).valid upper.1 ?_,upper⟩
  have yes := UriEncode.one size good (UriEncode.Encodes.done (m:=m))
  rw [UriEncode.single,no,UriEncode.print,ite_eq_left small] at yes
  exact yes

inductive Probe (p : Program) (u : Nat) : Route → Prop where
  | skipped (no : r ≠ .convert) (before : p.encoding = false → UriReject.helper u = some (escape u)) :
    Probe p u r
  | decode (kind : p.encoding = false) (helper : UriReject.helper u = some (escape u))
    (call : Decoded p.mode u) : Probe p u .convert
  | encode (kind : p.encoding = true) (call : Encoded p.mode u)
    (helper : UriReject.helper u = some (escape u)) : Probe p u .convert

def Iteration (p : Program) (u : Nat) :=
  Make [u] ∧ Filter p u (route p u) ∧ Probe p u (route p u)

theorem iteration (p : Program) (small : u < 128) : Iteration p u := by
  have search := filter p u
  have fmt := (UriReject.format (Nat.lt_trans small (by decide))).2.1
  refine ⟨make_one (Nat.lt_trans small (by decide)),search,?_⟩
  by_cases use : route p u = .convert
  · have no := search.skipped small
    rw [use] at no
    rw [use]
    rw [Program.skip] at no
    cases eq : p.encoding
    · rw [eq] at no; exact .decode eq fmt (decoded small no)
    · rw [eq] at no; exact .encode eq (encoded small no) fmt
  · exact .skipped use (fun _ => fmt)

def calls (p : Program) : Nat → Nat
  | 0 => 0
  | n+1 => calls p n + (if p.events n then 1 else 0)

def Program.total (p : Program) : Nat :=
  match p.encoding,p.mode with
  | false,.uri => 117
  | false,.component => 128
  | true,.uri => 46
  | true,.component => 57

set_option maxHeartbeats 3000000 in
theorem counted (p : Program) : calls p 128 = p.total := by
  obtain ⟨enc,m⟩ := p
  cases enc <;> cases m <;> kernel_rfl

structure Runs (p : Program) : Prop where
  reservedKeys : Dense p.first
  unescapedKeys : Dense p.second
  body : Steps (Iteration p) 128 0
  measured : calls p 128 = p.total

theorem runs (p : Program) : Runs p := by
  have empty : Dense [] := by intro _ bad;cases bad
  refine ⟨?_,?_,UriUnits.steps (by decide) (fun _ => iteration p),counted p⟩
  · rw [Program.first];cases p.mode
    · exact reserved_reads
    · exact empty
  · rw [Program.second];split
    · exact unescaped_reads
    · exact empty

def approved (p : Program) := decide (calls p 128 = p.total)

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun _ => runs p,fun ok => decide_eq_true ok.measured⟩

end JsProof.Test262.UriAscii
