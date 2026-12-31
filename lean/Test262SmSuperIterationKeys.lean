import Test262SmSuperIterationWrite

/-!
Walk the object and its prototype, running assignment between successive keys. Each hit increments the local number exactly and leaves the source intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperIteration
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

namespace Keys
def source (p : Program) :=
  ((receiver 0).put (key "prop1") (.fresh (num p.left))).put (key "prop2") (.fresh (num p.right))
def cl (p : Program) := TargetSuper.fresh TargetSuper.origin p.cls 0 SmSuperSpread.initial
def start (p : Program) := enter (cl p) 8
def before (p : Program) := ((start p).allocate (source p)).2
def cell (field : String) := (receiver 8).put (key "prop") (.fresh (str field))
def updated (p : Program) (field : String) := stack (cl p) [cell field,source p]
def middle (p : Program) := updated p "prop1"
def done (p : Program) := updated p "prop2"

def body (k : Text) : Store → Option Store := loopAssign true 8 10 (.primitive (.text k))
def keys := [ascii "prop1",ascii "prop2"]

theorem first (p : Program) :
    Hit (before p) 8 10 0 (str "prop1") (middle p) := by
  have write : Written (before p) 8 10 "prop" (str "prop1")
      ((before p).setNode 10 (cell "prop1")) :=
    written (o:=TargetSuper.proto (some 0) 9) rfl rfl rfl rfl (.create (o:=receiver 8) rfl rfl rfl)
  exact ⟨write,get_iff.mpr rfl,SmClassLoop.advance (by decide) (by decide)⟩

theorem second (p : Program) :
    Hit (middle p) 8 10 1 (str "prop2") (done p) := by
  have write := written (home:=8) (recv:=10) (field:="prop") (v:=str "prop2") (h:=middle p)
    (o:=TargetSuper.proto (some 0) 9) rfl rfl rfl rfl
    (.replace (o:=cell "prop1") (old:=str "prop1") (e:=true) (c:=true) rfl rfl)
  exact ⟨write,get_iff.mpr rfl,SmClassLoop.advance (by decide) (by decide)⟩

def execute (p : Program) : FunctionNew.Base.Body Unit := fun i h => do
  guard (i = 10)
  let (ks,t) ← ForIn.run body 7 (h.allocate (source p)).2 (ForIn.start 11)
  guard (ks = keys)
  pure (.normal .undef,t)

structure Trace (p : Program) : Prop where
  first : Hit (before p) 8 10 0 (str "prop1") (middle p)
  second : Hit (middle p) 8 10 1 (str "prop2") (done p)
  sourceKept : (done p).node 11 = some (source p)
  walk : ForIn.Walk body (before p) (ForIn.start 11) keys (done p)
  constructor : FunctionNew.Base.Constructed deny (execute p) 0 9 1 (cl p) (.normal (.object 10),done p)

theorem ran (p : Program) : Trace p := by
  have enumeration : ForIn.run body 7 (before p) (ForIn.start 11) = some (keys,done p) := rfl
  have invocation : execute p 10 (start p) = some (.normal .undef,done p) :=
    repack (show (guard (10 = 10) : Option Unit) = some () from rfl) (repack enumeration rfl)
  exact ⟨first p,second p,rfl,ForIn.sound enumeration,
    .entered (out:=(.normal .undef,done p)) (i:=10) (value:=.object 8) (t:=cl p) (u:=start p)
      (get_iff.mpr rfl) rfl invocation⟩

end Keys

end JsProof.Test262.SmSuperIteration
