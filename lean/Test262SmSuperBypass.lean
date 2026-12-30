import Test262SmSuperBypassSkip
import Test262SmSuperBypassStatic

/-!
The compared results come from the relevant actual descriptor and receiver reads, or from two uses of the same intrinsic object-tag operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperBypass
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
open SmSuperHome (Creates creates putMethod)

def approved : Program → Bool
  | .basic _ => HarnessSelf.equal tag tag
  | .statics p => HarnessSelf.equal (flag p.flag) (flag p.observed) &&
      HarnessSelf.equal (num p.getter) (num p.expected)
  | .skips p => HarnessSelf.equal (text p.next) (text p.check) &&
      (HarnessSelf.equal (text p.locked) (text p.prior) &&
       HarnessSelf.equal (text p.written) (text p.expected))

def Runs : Program → Prop
  | .basic v => Plain.Both v
  | .statics p => Static.Trace p ∧
      Get deny (Static.descriptor p) 16 (key "value") (.object 16) 1
        (.normal (flag p.observed),Static.descriptor p) ∧
      Get (Static.calls p) (Static.descriptor p) 7 Static.accessor Static.recv 1
        (.normal (num p.expected),Static.descriptor p)
  | .skips p => Skip.Shape p ∧ Skip.Writes p ∧
      Get deny (Skip.second p) 14 (key "prop") Skip.recv 1 (.normal (text p.check),Skip.second p) ∧
      Get deny (Skip.second p) 14 Skip.k Skip.recv 2 (.normal (text p.prior),Skip.second p) ∧
      Get deny (Skip.third p) 14 Skip.k Skip.recv 1 (.normal (text p.expected),Skip.third p)

theorem asserted {h : Store} {i k recv fuel x t} {ops : Calls Unit}
    (got : Get ops h i k recv fuel (.normal x,t)) (y : V) :
    HarnessSelf.equal x y = true ↔ Get ops h i k recv fuel (.normal y,t) := by
  rw [HarnessSelf.same_iff]
  constructor
  · intro same;cases same;exact got
  · intro other;cases got.deterministic other;rfl

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | basic v => exact ⟨fun _ => Plain.both _,fun _ => rfl⟩
  | statics p =>
    have run := Static.trace p
    rw [approved,Runs,Bool.and_eq_true,asserted run.checked,asserted run.getter]
    exact ⟨fun ok => ⟨run,ok⟩,fun r => r.2⟩
  | skips p =>
    have run := Skip.writes p
    rw [approved,Runs,Bool.and_eq_true,asserted run.saved,Bool.and_eq_true,asserted run.inherited,
      asserted run.own]
    exact ⟨fun ok => ⟨Skip.shape _,run,ok⟩,fun r => r.2.2⟩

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

end JsProof.Test262.SmSuperBypass
