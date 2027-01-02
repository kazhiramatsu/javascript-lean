import JModelAsyncWaitInput
import Test262AtomicCell

/-!
One instruction converts its operands and writes the returned word
before checking the script's assertion. The trace carries each old
word and reply, including the control path of compareExchange.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitCell
open Test262 Test262.AtomicCell
open Objects.DataViews (Format)
open Flow.Linear (Code machine insist fetch)
open AsyncWaitInput (fetch_iff guard_iff)
variable {c : AtomicCell.Call} {cs : List AtomicCell.Call} {r : Record} {rs : List Record}
  {f : Format} {s t : Nat}

def call (f : Format) (c : AtomicCell.Call) : Code Nat Record :=
  .read fun before =>
    fetch (transfer f before c.step) fun reply =>
      .write reply.word (insist (c.check.holds f reply) (.done ⟨c,before,reply⟩))

theorem call_iff : Flow.Runs machine (call f c) s r t ↔
    r.call = c ∧ r.prior = s ∧ r.Checked f ∧ r.reply.word = t := by
  rw [call,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨reply,step,write⟩
    obtain ⟨observed,done⟩ := guard_iff.mp (Flow.Runs.write_iff.mp write)
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp done
    exact ⟨rfl,rfl,⟨transfer_iff.mp step,observed⟩,rfl⟩
  · rintro ⟨rfl,rfl,⟨step,observed⟩,rfl⟩
    exact ⟨r.reply,transfer_iff.mpr step,.write (guard_iff.mpr ⟨observed,.done⟩)⟩

def exec (f : Format) : List AtomicCell.Call → Code Nat (List Record)
  | [] => .done []
  | c :: cs => (call f c).bind fun first => (exec f cs).bind fun rest => .done (first :: rest)

theorem exec_iff : Flow.Runs machine (exec f cs) s rs t ↔ Executes f cs s ⟨rs,t⟩ := by
  induction cs generalizing s rs with
  | nil =>
    rw [exec,Flow.Runs.done_iff]
    exact ⟨fun ⟨a,b⟩ => by cases a; cases b; exact .done,fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons c cs ih =>
    rw [exec,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨first,u,one,more⟩
      obtain ⟨rfl,rfl,⟨step,check⟩,rfl⟩ := call_iff.mp one
      obtain ⟨rest,v,tail,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp last
      exact .next step check (ih.mp tail)
    · intro h
      cases h with
      | next step check tail =>
        exact ⟨⟨_,_,_⟩,_,call_iff.mpr ⟨rfl,rfl,⟨step,check⟩,rfl⟩,
          Flow.Runs.bind_iff.mpr ⟨_,_,ih.mpr tail,.done⟩⟩

theorem recovered (ok : Flow.Runs machine (exec f cs) s rs t) (h : r ∈ rs) :
    rs.map Record.call = cs ∧ r.Checked f ∧ r.call.check.Observed (f.box r.reply.result) :=
  ⟨(exec_iff.mp ok).sequence,(exec_iff.mp ok).entry h⟩

end JsProof.JSCert.Registered.AsyncWaitCell
