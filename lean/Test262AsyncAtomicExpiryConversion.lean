import Test262AsyncAtomicFast
import Test262AsyncAtomicDeadline
import ObjectStringConversion

/-!
Use the general ToNumber and ToPrimitive execution on a worker heap with the two parsed method definitions. Record receiver and arguments before timeout handling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicExpiry
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)
open AsyncAtomicNotify (Prototypes Exposed Present WaitState add sleeper)

inductive Arg where
  | direct
  | ordinary
  | exotic
  deriving Repr, Lean.ToExpr, DecidableEq

structure Invocation where
  fn : Objects.Value
  receiver : Objects.Value
  args : List Objects.Value
  deriving Repr, DecidableEq

abbrev Realm := Objects.Heap (List Invocation)

def prototypes : Prototypes := ⟨1,0⟩

def base : List Objects.Object :=
  let obj : Objects.Object := {prototype := some 0}
  [{},obj,obj.put Objects.Conversion.valueOfKey (.fresh (.object 4)),
   obj.put (.symbol 0) (.fresh (.object 5)),obj,obj]

def Linked (h : Realm) := ∃ more, h.nodes = base ++ more

def Arg.input : Arg → Objects.Value
  | .direct => .primitive (.flag true)
  | .ordinary => .object 2
  | .exotic => .object 3

def Arg.calls : Arg → List Invocation
  | .direct => []
  | .ordinary => [⟨.object 4,.object 2,[]⟩]
  | .exotic => [⟨.object 5,.object 3,[.primitive (.text (ascii "number"))]⟩]

def record (h : Realm) (a : Arg) : Realm := {h with extra := h.extra ++ a.calls}

def noGetter : Objects.Calls (List Invocation) :=
  fun _ _ _ h => (.typeError,h)

def callable (_ : Realm) : Objects.Value → Bool
  | .object 4 | .object 5 => true
  | _ => false

/-- Both method bodies return true. The trace keeps the exact call frame. -/
def invoke (h : Realm) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Objects.Outcome (List Invocation) Objects.Value) :=
  if callable h fn then
    some (.normal (.primitive (.flag true)),{h with extra := h.extra ++ [⟨fn,receiver,args⟩]})
  else none

def ops : Objects.Strings.Ops (List Invocation) where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  conversion := ⟨fun h i key => Objects.get noGetter h i key (.object i) 2,callable,invoke⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none

theorem converted (ok : Linked h) (a : Arg) :
    Objects.Strings.toNumber ops h a.input = some (.normal (.ofNat 1),record h a) := by
  obtain ⟨nodes,log⟩ := h
  obtain ⟨tail,eq⟩ := ok
  dsimp only at eq
  subst nodes
  cases a with
  | direct => rw [record,Arg.calls,List.append_nil]; rfl
  | ordinary | exotic => rfl

theorem linked (ok : Linked h) (a : Arg) (id : Nat) :
    Linked (AsyncAtomicNotify.allocate prototypes id (record h a)).2 := by
  obtain ⟨tail,eq⟩ := ok
  let t := record h a
  let k := t.nodes.length
  let first := AsyncAtomicNotify.shell prototypes
  let second := AsyncAtomicNotify.filled prototypes k
  refine ⟨(tail ++ [first]) ++ [second],?_⟩
  change ((h.nodes ++ [first]) ++ [second]) = _
  simp only [eq,List.append_assoc]

theorem waited (v : View) (valid : AtomicImmediate.admitted v.layout = true)
    (ok : Linked h) (a : Arg) :
    AtomicAccess.access .waitAsync v.layout.target AtomicCell.firstIndex () =
       (.ok ⟨v.layout.fixed.record,0,0⟩,()) ∧
    AtomicCell.integer (fmt v.layout) (v.word 0) = some 0 ∧
    Objects.Strings.toNumber ops h a.input = some (.normal (.ofNat 1),record h a) ∧
    AsyncAtomicDeadline.Finite 1 ∧
    AtomicImmediate.compared v.layout 0 = (inspected v.layout 0).reply.result ∧
    AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
      (inspected v.layout 0).reply.result (AtomicImmediate.clamp (.ofNat 1)) = none :=
  ⟨(AtomicImmediate.gate valid).1,by cases v <;> rfl,converted ok _,
    AsyncAtomicDeadline.finite_iff.mp rfl,by cases v <;> rfl,by cases v <;> rfl⟩

end JsProof.Test262.AsyncAtomicExpiry
