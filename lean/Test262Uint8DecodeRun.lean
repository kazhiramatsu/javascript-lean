import Test262Uint8DecodeEntry

/-!
Compose option reads with FromBase64 and the existing physical byte transfer. The report accounts only for complete quanta. A SyntaxError may still commit an exact prefix to the destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Decode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method Config)
open Uint8Encode (Memory Options)

abbrev Program := Suite Request

def deliver (r : Decoded) : Option Target → Option Output
  | none => some (create r)
  | some b => if ready b then some (commit b r) else none

inductive Delivered (r : Decoded) : Option Target → Output → Prop where
  | created : Created r out → Delivered r none out
  | stored : Committed b r out → Delivered r (some b) out

theorem deliver_iff (bound : Bounded n (cap dst) r) :
    deliver r dst = some out ↔ Delivered r dst out := by
  cases dst with
  | none =>
    rw [deliver,Option.some.injEq,create_iff bound]
    exact ⟨Delivered.created,fun d => by cases d with | created ok => exact ok⟩
  | some b =>
    rw [deliver]
    constructor
    · intro done
      split at done
      next safe =>
        cases done
        exact .stored ((commit_iff bound).mp ⟨safe,rfl⟩)
      next => cases done
    · intro entered
      cases entered with
      | stored ok =>
        have result := (commit_iff bound).mpr ok
        rw [ite_eq_left result.1,result.2]

def run (q : Request) :=
  if q.input.length < 2^53 then do
    let c ← setup q
    deliver (decoded q c) q.target
  else none

def Called (q : Request) (out : Output) :=
  q.input.length < 2^53 ∧ ∃ c r, Accepted q c ∧ DecodedAs q c r ∧ Delivered r q.target out

theorem call_iff : run q = some out ↔ Called q out := by
  rw [run]
  constructor
  · intro ok
    split at ok
    next small =>
      obtain ⟨c,entry,done⟩ := GeneratorMeta.unpack ok
      have decode := (decoded_iff (q := q) (c := c)).mp rfl
      exact ⟨small,c,_,setup_iff.mp entry,decode,(deliver_iff decode.bounded).mp done⟩
    next => cases ok
  · rintro ⟨small,c,r,entry,decode,done⟩
    rw [ite_eq_left small,setup_iff.mpr entry]
    change deliver (decoded q c) q.target = some out
    rw [decoded_iff.mpr decode]
    exact (deliver_iff decode.bounded).mpr done

theorem Called.unique (left : Called q a) (right : Called q b) : a = b :=
  Option.some.inj ((call_iff.mpr left).symm.trans (call_iff.mpr right))

theorem Called.abrupt (ok : Called q (.syntax (some after))) :
    ∃ b c r, q.target = some b ∧ Accepted q c ∧ DecodedAs q c r ∧ r.syntaxError = true ∧
      after = b.put r.bytes ∧ ∀ id, ∃ h t, Copied b r id h t := by
  obtain ⟨_,c,r,entry,run,result⟩ := ok
  generalize eq : q.target = dst at result
  cases result with
  | created no => cases no
  | stored yes => exact ⟨_,c,r,rfl,entry,run,yes.abrupt⟩

theorem Called.success (ok : Called q (.stored after report)) :
    ∃ b c r, q.target = some b ∧ Accepted q c ∧ DecodedAs q c r ∧ r.syntaxError = false ∧
      after = b.put r.bytes ∧ report = ⟨r.read,r.written⟩ ∧
      report.read ≤ q.input.length ∧ report.written ≤ b.view.length ∧
      after.view.length = b.view.length ∧ after.bytes.length = b.bytes.length := by
  obtain ⟨_,c,r,entry,run,result⟩ := ok
  generalize eq : q.target = dst at result
  cases result with
  | created no => cases no
  | stored yes =>
    obtain ⟨normal,rfl,rfl,_⟩ := yes.normal
    have bound := run.bounded
    rw [eq] at bound
    exact ⟨_,c,r,rfl,entry,run,normal,rfl,rfl,bound.chars,bound.writes,yes.unchanged⟩

theorem Called.new_array (ok : Called q (.fresh xs)) :
    q.target = none ∧ Viewed (.full xs) := by
  obtain ⟨_,_,_,_,_,result⟩ := ok
  generalize eq : q.target = dst at result
  cases result with
  | created yes => cases yes with | success _ view => exact ⟨rfl,view⟩
  | stored no => cases no.finish

def approved (array : Bool) (p : Program) :=
  (helper p == array) && !p.isEmpty && passed run p

def Runs (array : Bool) (p : Program) :=
  helper p = array ∧ p.isEmpty = false ∧ Executed Called p

theorem approved_iff {array p} : approved array p = true ↔ Runs array p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    passed_iff call_iff,Runs,and_assoc]

end JsProof.Test262.Uint8Decode
