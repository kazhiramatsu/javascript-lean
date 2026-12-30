import Test262SmTypedBufferRun

/-!
Keep the projected buffer state intact and thread one error heap across every attempt in source order. A RangeError is freshly allocated and caught for each failing constructor. A successful length check preserves that heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBuffer
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open TypedCtorBuffer (Argument Call Claim Check Backing Observable Satisfied)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Region (Fault Constructed run)
open SmClassMembers (same endCheck)
open SmIntrinsicError (Ready Checked next)
open TryCatch (World)
open Values (Number)

def nextHeap (q : Step) (h : World) :=
  match q.expect with
  | .reject => next .range h
  | .size _ => h

def receipt (q : Step) (h : World) (o : Except Fault TypedArrays.Witness) : Prop :=
  match q.expect with
  | .reject => (∃ f : Fault, o = Except.error f ∧ f.error = DataViews.Error.rangeError) ∧
      Checked .range h (nextHeap q h)
  | .size n => ∃ w : TypedArrays.Witness, o = Except.ok w ∧ w.length = some n ∧ nextHeap q h = h

theorem recorded {s q o h} (ok : One s q o) (ready : Ready h) :
    receipt q h o ∧ Ready (nextHeap q h) := by
  unfold receipt nextHeap
  cases size : q.expect with
  | size n =>
    obtain ⟨w,x,y,_⟩ := accepts_length ok size
    exact ⟨⟨w,x,y,rfl⟩,ready⟩
  | reject => exact ⟨⟨rejects_range ok size,ready.checked _⟩,ready.after _⟩

inductive Checks (b : Bank) : World → List Step → World → Prop where
  | done : Checks b h [] h
  | more {q : Step} {s : Slot} {o : Except Fault TypedArrays.Witness} {h : World} {qs : List Step} {t : World} : b.resolve q.name = some s → Created s → One s q o → receipt q h o →
      Checks b (nextHeap q h) qs t → Checks b h (q :: qs) t

def go (b : Bank) : List Step → Bool
  | [] => true
  | q::qs =>
    match b.resolve q.name with
    | none => false
    | some s => check s q && go b qs

theorem Checks.proof {b h steps t} (ok : Checks b h steps t) : go b steps = true := by
  induction ok with
  | done => rfl
  | more found _ one _ _ ih =>
    rw [go,found]
    exact Bool.and_eq_true_iff.mpr ⟨check_iff.mpr ⟨_,one⟩,ih⟩

theorem verifiedChecks {b h steps} (bank : Allocated b) (ready : Ready h) (ok : go b steps = true) :
    ∃ t, Checks b h steps t := by
  induction steps generalizing h with
  | nil => exact ⟨_,.done⟩
  | cons q qs ih =>
    rw [go] at ok
    cases found : b.resolve q.name with
    | none => rw [found] at ok;cases ok
    | some s =>
      rw [found] at ok
      obtain ⟨test,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨o,one⟩ := check_iff.mp test
      have row := recorded one ready
      obtain ⟨t,trail⟩ := ih row.2 rest
      exact ⟨t,.more found (selected bank found).1 one row.1 trail⟩

def errors : List Step → Nat
  | [] => 0
  | q::qs => match q.expect with
    | .size _ => errors qs
    | .reject => errors qs + 1

theorem Checks.count {b h steps t} (ok : Checks b h steps t) :
    t.nodes.length = h.nodes.length + errors steps := by
  induction ok with
  | done => rfl
  | @more q s o h qs _ _ _ _ slip _ ih =>
    rw [ih,errors]
    unfold receipt at slip
    cases oracle : q.expect with
    | size =>
      rw [oracle] at slip
      obtain ⟨_,_,_,eq⟩ := slip
      rw [eq]
    | reject =>
      rw [oracle] at slip
      rw [slip.2.effects.1,Nat.add_assoc,Nat.add_comm 1]

def approved (p : Program) := p.bank.safe && go p.bank p.checks
def Runs (p : Program) := Allocated p.bank ∧ ∃ t, Checks p.bank HarnessSelf.initial p.checks t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,allocation_iff]
  exact ⟨fun ok => ⟨ok.1,verifiedChecks ok.1 SmIntrinsicError.initial ok.2⟩,
    fun ⟨bank,_,ok⟩ => ⟨bank,ok.proof⟩⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedBuffer
