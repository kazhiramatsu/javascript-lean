import Test262SmSuperHomeTrace

/-!
Final comparison reads the output and independent expected literal. Every successful replay determines both array entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

open Loop (want1 want2 x y)
open HarnessArray (observes Compared sameAt)
def heap (p : Program) := SmSuperDelete.project (Loop.result p)
def actual : HarnessArray.Receiver := ⟨29,2⟩
def wanted : HarnessArray.Receiver := ⟨43,2⟩

theorem match_iff {p i a b}
    (readA : observes (heap p) actual i a) (readB : observes (heap p) wanted i b) :
    sameAt (heap p) actual wanted i ↔ HarnessSelf.equal a b = true := by
  rw [HarnessSelf.same_iff]
  constructor
  · rintro ⟨v,hb,ha⟩
    unfold observes at *
    rw [readA] at ha
    rw [readB] at hb
    cases ha;cases hb;rfl
  · intro e
    cases e
    exact ⟨_,readB,readA⟩

def approved (p : Program) :=
  HarnessSelf.equal (x p) (want1 p) && HarnessSelf.equal (y p) (want2 p)

structure Runs (p : Program) : Prop where
  bindings : Bindings p.primitive
  loop : Loop.Trace p
  compared : Compared (heap p) actual wanted true

set_option maxHeartbeats 1400000 in
theorem approved_iff {p} : approved p = true ↔ Runs p := by
  have left := match_iff (p:=p) (i:=0) (a:=x p) (b:=want1 p) rfl rfl
  have right := match_iff (p:=p) (i:=1) (a:=y p) (b:=want2 p) rfl rfl
  rw [approved,Bool.and_eq_true,← left,← right]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨bindings _,Loop.trace _,⟨⟨by decide,rfl⟩,⟨by decide,rfl⟩,
      .inl ⟨rfl,.next a (.next b .done)⟩⟩⟩
  · intro r
    rcases r.compared.2.2 with ⟨_,walk⟩ | ⟨_,bad⟩
    · exact ⟨HarnessArray.all_equal walk rfl 0 (by decide),HarnessArray.all_equal walk rfl 1 (by decide)⟩
    · cases bad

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

end JsProof.Test262.SmSuperHome
