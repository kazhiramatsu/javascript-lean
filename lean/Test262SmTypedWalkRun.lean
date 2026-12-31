import Test262SmTypedWalkMethod
import Test262SmTypedWalkDeep
import Test262SmTypedWalkReject
import Test262SmTypedWalkString

/-!
Every admitted constructor reaches the same source assertions. Method lookup is projected separately in each pristine realm. The final receiver is constructed in the peer realm with its native constructor even when the source constructor is a shared-array wrapper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)

structure Sample where
  input : Input
  expected : List Row
  deriving Lean.ToExpr

def Sample.actual (s : Sample) (k : Indexed.Kind) := rows k 0 s.input.values

structure Program where
  kind : Indexed.Kind
  arity : Nat
  name : Text
  spreads : List Sample
  direct : Sample
  across : Sample
  into : Input
  text : Text
  deriving Lean.ToExpr

def checkSample (k : Indexed.Kind) (s : Sample) :=
  checkInput s.input && checked (array (s.actual k)) (array s.expected)

def Correct (k : Indexed.Kind) (s : Sample) :=
  Checked s.input ∧ Deep (array (s.actual k)) (array s.expected)

theorem sample_iff : checkSample k s = true ↔ Correct k s := by
  rw [checkSample,Bool.and_eq_true,input_iff,checked_iff,Correct]

def approved (p : Program) :=
  decide (p.arity = 0 ∧ p.name = ascii (label p.kind)) &&
  p.spreads.all (checkSample p.kind) &&
  checkInput p.direct.input && manual (p.direct.actual p.kind) p.direct.expected &&
  checkSample p.kind p.across && toStringOk p.kind p.into p.text

structure Checks (p : Program) : Prop where
  metadata : p.arity = 0 ∧ p.name = ascii (label p.kind)
  spread : ∀ s ∈ p.spreads, Correct p.kind s
  created : Checked p.direct.input
  manual : Manual (p.direct.actual p.kind) p.direct.expected
  across : Correct p.kind p.across
  into : Stringified p.kind p.into p.text

theorem spread_iff {k : Indexed.Kind} {xs : List Sample} :
    xs.all (checkSample k) = true ↔ ∀ s ∈ xs, Correct k s := by
  rw [Values.checked_all]
  exact ⟨fun h s mem => sample_iff.mp (h s mem),fun h s mem => sample_iff.mpr (h s mem)⟩

theorem checks_iff : approved p = true ↔ Checks p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,spread_iff,input_iff,manual_iff,sample_iff,stringified_iff]
  constructor
  · exact fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨a,b,c,d,e,f⟩
  · exact fun h => ⟨⟨⟨⟨⟨h.metadata,h.spread⟩,h.created⟩,h.manual⟩,h.across⟩,h.into⟩

structure Task (p : Program) (c : Ctor) : Prop where
  methods : Surface c p.kind
  length : HarnessSelf.equal (num 0) (num p.arity) = true
  name : HarnessSelf.equal (GeneratorMeta.str (label p.kind)) (.primitive (.text p.name)) = true
  spread : ∀ s ∈ p.spreads, Walk c p.kind s.input ∧ Correct p.kind s
  direct : Walk c p.kind p.direct.input ∧ Manual (p.direct.actual p.kind) p.direct.expected
  across : Walk c p.kind p.across.input ∧ Correct p.kind p.across
  into : Walk (peer c) p.kind p.into ∧ Stringified p.kind p.into p.text
  invalid : Rejected c p.kind

theorem task (ok : Checks p) (member : c ∈ roster .any) : Task p c := by
  refine ⟨surface _ _,?_,?_,?_,⟨walked _ member ok.created,ok.manual⟩,
    ⟨walked _ member ok.across.1,ok.across⟩,⟨walked _ (peer_mem member) ok.into.input,ok.into⟩,
    rejected member _⟩
  · rw [ok.metadata.1]
    exact (HarnessSelf.same_iff ..).mpr rfl
  · rw [ok.metadata.2]
    exact (HarnessSelf.same_iff ..).mpr rfl
  · exact fun s hit => ⟨walked _ member (ok.spread s hit).1,ok.spread s hit⟩

def Runs (p : Program) := Checks p ∧ SmTypedShell.Complete .any (Task p) 10

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [checks_iff]
  exact ⟨fun h => ⟨h,SmTypedShell.complete_iff.mpr fun _ mem => task h mem⟩,And.left⟩

theorem each (run : Runs p) (member : c ∈ roster .any) : Task p c :=
  SmTypedShell.complete_iff.mp run.2 c member

end JsProof.Test262.SmTypedWalk
