import Test262TemporalDefault

/-!
A single method receiver is shared by the calls. Every argument literal
belongs to its own call, including the two bags of Duration.compare.
An arrow argument is distinct from an omitted options parameter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInlineOptions
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live Fixture)
open TemporalTypes (Part Atom Stored Clean Bag)
open TemporalDefault (Expect Slot Amount)
open Constrain (Form)
open GeneratorMeta (ascii)

inductive Subject where
  | factory (family : Family)
  | member (input : Input) (op : TemporalInvalid.Op)
  | compare
  deriving Lean.ToExpr

def Subject.site : Subject → Site
  | .factory f => ⟨f,.fromString⟩
  | .member x op => ⟨x.family,op⟩
  | .compare => ⟨.duration,.compare⟩

def Subject.initial : Subject → Option Amount
  | .member x _ => some (.instanceOf x)
  | _ => none

inductive Arguments where
  | literal (fields : Bag)
  | durations (first second : Bag)
  | utc
  deriving Lean.ToExpr

inductive Expected where
  | date (test : Expect)
  | integer (n : Int)
  deriving Lean.ToExpr

def Expected.helper : Expected → Bool
  | .date (.helper ..) => true
  | _ => false

structure Row where
  args : Arguments
  options : Form
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  subject : Subject
  first : Row
  second : Row
  deriving Lean.ToExpr

inductive Outcome where
  | fresh (v : Payload)
  | number (n : Int)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

end JsProof.Test262.TemporalInlineOptions
