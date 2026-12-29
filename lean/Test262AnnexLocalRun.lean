import Test262AnnexLocalGlobal
import Test262AnnexLocalNested
import Test262AnnexConflictArgument

/-!
The interpreter records the successful sameValue operands and the exception classes in order. The nested Script is scanned and parsed from its UTF-16 argument before the transfer. All accepted top-level expressions return undefined, and an empty Script completion is normalized to undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)

open Values (Text)
open AsyncFromSync (take)
open AnnexEval (Reader)

def argumentSequence (n : Nat) : Option (List V) := do
  let (a,t) ← calls .empty {}
  let (b,u) ← calls .omitted t
  let (c,w) ← calls .rest u
  let (l,r,z) ← parameter (num n) w
  pure (a ++ b ++ c ++ [str (w.functions.typeof l),str (z.functions.typeof r)])

def implicitValues := [str "[object Arguments]",Objects.Value.undef,.undef,str "function"]
def expectedArguments := implicitValues ++ implicitValues ++ implicitValues ++
  [str "number",str "number"]

theorem fourteen (n) : argumentSequence n = some expectedArguments := by
  let transfer (s : State) :=
    (named {s with functions := (s.functions.fresh .plain argumentsObject).2} "arguments").2
  let t := transfer {}
  let u := transfer t
  let w := transfer u
  rw [argumentSequence,four]
  change (do
    let (b,u) ← calls .omitted t
    let (c,w) ← calls .rest u
    let (l,r,z) ← parameter (num n) w
    pure (implicitValues ++ b ++ c ++ [str (w.functions.typeof l),str (z.functions.typeof r)])) = _
  rw [four]
  change (do
    let (c,w) ← calls .rest u
    let (l,r,z) ← parameter (num n) w
    pure (implicitValues ++ implicitValues ++ c ++
      [str (w.functions.typeof l),str (z.functions.typeof r)])) = _
  rw [four]
  rfl

def secondScript : Reader Unit := fun ts => do
  pure ((),← take [.word "var",.word "x",.semi,.word "let",.word "test262Fn",.semi] ts)

inductive Topic where
  | arguments (n : Nat)
  | enclosed (a b : Nat)
  | guarded (form : Form)
  | duplicate (selection : Bool)
  | collision (text : Text)
  deriving Lean.ToExpr

def Topic.host : Topic → Bool
  | .collision _ => true
  | _ => false

structure Program where
  topic : Topic
  expected : List Literal
  deriving Lean.ToExpr

structure Output where
  readings : List V
  errors : List Rejection
  deriving DecidableEq

def Topic.model : Topic → Output
  | .arguments _ => ⟨expectedArguments,[]⟩
  | .enclosed a _ => ⟨[num a],[]⟩
  | .guarded _ => ⟨[.undef,.undef],[]⟩
  | .duplicate _ => ⟨[],[]⟩
  | .collision _ => ⟨[],[.syntax,.reference]⟩

def Topic.valid : Topic → Prop
  | .collision raw => AnnexConflict.textArgument secondScript [raw] = some ()
  | _ => True

def execute : Topic → Option Output
  | .arguments n => do pure ⟨← argumentSequence n,[]⟩
  | .enclosed a b => do pure ⟨← nested a b,[]⟩
  | .guarded form => do pure ⟨← observed form,[]⟩
  | .duplicate selection => do
    let _ ← doubleBlock selection {}
    pure ⟨[],[]⟩
  | .collision raw => do
    let () ← AnnexConflict.textArgument secondScript [raw]
    pure ⟨[],← conflict⟩

theorem recovered {raw} (ok : (Topic.collision raw).valid) :
    AnnexConflict.Decoded secondScript [raw] () := AnnexConflict.text_sound ok

theorem execute_iff (topic : Topic) :
    execute topic = some out ↔ topic.valid ∧ topic.model = out := by
  cases topic with
  | arguments n => rw [execute,fourteen]; exact ⟨fun h => ⟨trivial,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  | enclosed a b => rw [execute,nest]; exact ⟨fun h => ⟨trivial,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  | guarded form =>
    obtain ⟨_,_,_,_,_,_,_,_,read⟩ := readback form
    rw [execute,read]
    exact ⟨fun h => ⟨trivial,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  | duplicate selector =>
    have ok := (no_alias selector {}).1
    rw [execute,ok]
    exact ⟨fun h => ⟨trivial,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  | collision raw =>
    rw [execute,stopped.2.2.2.2.2.2]
    constructor
    · intro done
      obtain ⟨⟨⟩,dec,eq⟩ := unpack done
      exact ⟨dec,Option.some.inj eq⟩
    · rintro ⟨valid,rfl⟩
      change AnnexConflict.textArgument secondScript [raw] = some () at valid
      rw [valid];rfl

end JsProof.Test262.AnnexLocal
