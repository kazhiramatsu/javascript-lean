import Test262UsingDraftModel

/-!
Draft-only profile. A declaration occurs inside a lexical block with
a nonempty binding list, immutable bindings and explicit semicolon.
No line terminator is admitted after using. The caller's script may
contain an earlier numeric expression statement. All code is parsed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.UsingDraft
open AsyncFromSync (take tight)
open GeneratorMeta (unpack)

def rest : Nat → Tokens → Option (List Binding)
  | _,[⟨.semi,_⟩,⟨.rc,_⟩] => some []
  | n+1,⟨.comma,_⟩ :: ts => do
    let (b,tail) ← readBinding .immutable ts
    return b :: (← rest n tail)
  | _,_ => none

def block (initial : Option Scalar) : Tokens → Option Program
  | ⟨.lc,_⟩ :: ts => do
    let after ← take [.word "using"] ts
    let (b,tail) ← readBinding .immutable (← tight after)
    return ⟨initial,b,← rest tail.length tail⟩
  | _ => none

def read (_ : Bool) (ts : Tokens) : Option Program :=
  let (initial,tail) := prior ts
  block initial tail

def driver : Driver Program := ⟨read,fun _ => true,Program.eval⟩

theorem separate {strict ts p} (ok : read strict ts = some p) :
    readFlat strict ts = none := by
  rw [read] at ok
  rw [readFlat]
  cases h : prior ts with
  | mk init rest =>
    rw [h] at ok
    cases rest with
    | nil => cases ok
    | cons x xs =>
      cases x with
      | mk token line => cases token <;> first | rfl | cases ok

theorem step {strict w a o t} (ok : Step driver strict w a o t) :
    ∃ ts p, nested a.text = some ts ∧ read strict ts = some p ∧
      readFlat strict ts = none ∧ admitted p.items ∧
      o.raw = ⟨.normal,p.prior⟩ ∧ a.expected.datum = (p.prior.getD .undef).datum ∧
      (a.sink = .direct → t.globals = w.globals) := by
  obtain ⟨ts,p,s,tokenized,parsed,run,_,after⟩ := ok.computation
  obtain ⟨result,allowed,_⟩ := completion (p := p) run
  refine ⟨ts,p,tokenized,parsed,separate parsed,allowed,result,?_,?_⟩
  · rw [← ok.agrees,ok.value,result]
    rfl
  · intro inline
    rw [after,inline]
    exact (private_environment w s strict true (.inr rfl)).2

theorem frame {strict w tests events t}
    (history : Sequence driver strict w tests events t)
    (direct : ∀ a ∈ tests, a.sink = .direct) :
    t.globals = w.globals := by
  induction history with
  | done => rfl
  | more first _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,outside⟩ := step first
    exact (ih (fun a m => direct a (List.mem_cons_of_mem _ m))).trans
      (outside (direct _ (List.mem_cons_self ..)))

end JsProof.Test262.Completions.UsingDraft
