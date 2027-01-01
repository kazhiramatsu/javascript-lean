import JPreservationBridgeGrammar

/-!
A non-local transfer from a while to a labelled do-while. Both
readers must preserve the target. The label set on the outer loop
contains the empty and named labels in annotation order, while the
block resets the label set on the inner loop. See JsSyntaxInfos.v
73–78 and JSyntaxOps.annotate.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)

def key := units [111,117,116,101,114]
def name := Labeled.named key
def labels := ls [emptyLab,name]

theorem key_text : key = text "outer" := by rfl

theorem key_ok : Name key :=
  ⟨[111,117,116,101,114],rfl,by simp [Values.Text.Valid],by decide⟩

theorem key_source : Source .t_label name :=
  .node rfl (.group13 .label_string_1) r303 (.args (.text key_ok) .noArgs)

theorem labels_source : Source (.seq .t_label) labels :=
  .cons .emptyLabel (.cons key_source .nil)

theorem labels_typed : Has (.seq .t_label) labels := by
  have tail : Has (.seq .t_label) (ls [name]) :=
    has_op (.group6 .sym47) (.cons (Labeled.named_label key_ok).typed
      (.cons (@F.nil_0 .t_label).property .nil)) (Sequence.singleton_list key_source.clean)
  have xs : Source (.seq .t_label) (ls [name]) := .cons key_source .nil
  exact has_op (.group6 .sym47) (.cons .nullary (.cons tail .nil))
    (compute_eq r47 (both_ok (Source.clean .emptyLabel) xs.clean) rfl)

def kind : Jump → Exit
  | .stop => .stop (some "outer")
  | .more => .next (some "outer")

def jump : Jump → T
  | .stop => .node "stat_break" [name]
  | .more => .node "stat_continue" [name]

structure Nested where
  before : Arm
  transfer : Jump
  after : Arm

def Nested.spelling (a : Nested) : List Lexeme :=
  [.word "outer",.colon,.word "do",.lc,.word "while",.lp,.word "true",.rp,.lc] ++
    words a.before ++ [.word a.transfer.keyword,.word "outer",.semi] ++
    words a.after ++ [.rc,.rc,.word "while",.lp,.word "false",.rp]

def Nested.items (a : Nested) :=
  (values a.before ++ [Statement.jump (kind a.transfer)]) ++ values a.after

def Nested.inner (a : Nested) := Statement.loop .none (.literal (.bool true)) .none (.block a.items)

def Nested.statement (a : Nested) :=
  Statement.label "outer" (.once ["outer"] (.block [a.inner]))

def Nested.body (a : Nested) :=
  Sequence.block ((terms a.before ++ [jump a.transfer]) ++ terms a.after)

def Nested.pre (a : Nested) (labs : T) := Loop.loop labs (Branch.literal true).val a.body

def Nested.post (a : Nested) (outside inside : T) :=
  PostLoop.loop outside (Branch.literal false).val (Sequence.block [a.pre inside])

def Nested.code (a : Nested) (outside inside : T) := Labeled.wrap key (a.post outside inside)

def Nested.log (a : Nested) : List Event :=
  match a.transfer with
  | .stop => [.test true]
  | .more => [.test true,.test false]

def Nested.component (a : Nested) : Component :=
  ⟨a.spelling,true,a.statement,a.code nilV nilV,a.code labels Loop.plain,
    output a.before,(output a.before).getD .undef,a.log⟩

def Nested.prepend (x : Constant) (a : Nested) := {a with before := x :: a.before}

theorem Nested.prepend_items (x : Constant) (a : Nested) :
    (a.prepend x).items = .value x.value :: a.items := rfl

def readBody : (ys : List Statement) → Option (Image Nested.items ys)
  | .jump (.stop (some "outer")) :: xs => do
    let rest ← arm xs
    return ⟨⟨[],.stop,rest.val⟩,by (conv => lhs; rw [rest.property]); rfl⟩
  | .jump (.next (some "outer")) :: xs => do
    let rest ← arm xs
    return ⟨⟨[],.more,rest.val⟩,by (conv => lhs; rw [rest.property]); rfl⟩
  | .value v :: xs => do
    let x ← constant v
    let rest ← readBody xs
    return ⟨rest.val.prepend x.val,by
      rw [Nested.prepend_items]
      conv => lhs; rw [x.property,rest.property]⟩
  | _ => none

def read : (s : Statement) → Option (Image Nested.statement s)
  | .label "outer" (.once ["outer"] (.block
      [.loop .none (.literal (.bool true)) .none (.block ys)])) => do
    let a ← readBody ys
    return ⟨a.val,by (conv => lhs; rw [a.property]); rfl⟩
  | _ => none

def grammar : Grammar Nested := ⟨Nested.component,read⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Outer
