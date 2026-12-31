import Test262SmTypedShellRead

/-!
Each iteration reads the current constructor. Descriptor expectations refer directly to SameValue on the exposed primitive fields. The call tests stop before constructor-body effects, including every possible continuation of the shared wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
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

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


open IntrinsicOwn (Reads)
def agrees (c e w : Bool) (n : Nat) := decide (flag true = flag c ∧
  flag false = flag e ∧ flag true = flag w ∧ num 1 = num n)

def approved : Program → Bool
  | .call _ => true
  | .descriptor c e w n => agrees c e w n

structure Described (c e w : Bool) (n : Nat) (entry : Ctor) : Prop where
  actual : Surface entry
  configurable : Reads (created entry) 15 (key "configurable") (flag c)
  enumerable : Reads (created entry) 15 (key "enumerable") (flag e)
  writable : Reads (created entry) 15 (key "writable") (flag w)
  length : Reads (created entry) 12 lengthKey (num n)
  refused : NeverConstruct entry

theorem unique {h : Store} {i k x y} (a : Reads h i k x) (b : Reads h i k y) : x = y := by
  have eq := Option.some.inj ((get_iff.mp (a deny)).symm.trans (get_iff.mp (b deny)))
  cases eq
  rfl

theorem described_iff {c e w n entry} : Described c e w n entry ↔ agrees c e w n = true := by
  constructor
  · intro ok
    exact decide_eq_true ⟨unique ok.actual.configurable ok.configurable,
      unique ok.actual.enumerable ok.enumerable,unique ok.actual.writable ok.writable,
      unique ok.actual.length ok.length⟩
  · intro ok
    have s := surface entry
    unfold agrees at ok
    obtain ⟨a,b,f,d⟩ := of_decide_eq_true ok
    exact ⟨s,a ▸ s.configurable,b ▸ s.enumerable,f ▸ s.writable,d ▸ s.length,refusal _⟩

def Runs : Program → Prop
  | .call arg => Complete .any (fun c => ∀ body, Routes c body arg) 5
  | .descriptor c e w n => Complete .any (Described c e w n) 1

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | call arg =>
    exact ⟨fun _ => complete_iff.mpr (fun entry _ body => routes entry body arg),fun _ => rfl⟩
  | descriptor c e w n =>
    refine ⟨fun ok => complete_iff.mpr (fun _ _ => described_iff.mpr ok),?_⟩
    intro ok
    have hit : Ctor.mk .int8 false ∈ roster .any := .head _
    exact described_iff.mp (complete_iff.mp ok _ hit)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedShell
