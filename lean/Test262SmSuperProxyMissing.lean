import Test262SmSuperProxyRead

/-!
The source spells consruct. The missing method produces TypeError after its arguments. Under the corrected spelling the same user-provided newTarget succeeds with Object.prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)
open SmSuperDispatch (Form)
open Objects.Proxies
open FunctionNew (ordinary)

def reflection : Object :=
  {prototype:=some 0,properties:=[GeneratorMeta.hidden "construct" (.object 5) true]}

def roots : Store :=
  let h := (FunctionNew.start.allocate (Arrays.build (some 0) 0 [])).2
  let h := (h.allocate (GeneratorMeta.fn 1 "construct" 2)).2
  (h.allocate reflection).2

def declarations (p : Program) (h : Store) :=
  TargetSuper.fresh TargetSuper.origin p.parent 0 (ordinary h "get" 3).2

def start (p : Program) := declarations p (ordinary roots p.fallback 0).2

def assigned (p : Program) : Store :=
  let h := (roots.allocate (FunctionNew.ordinaryPrototype 8)).2
  let replacement := (FunctionNew.ordinaryFunction p.fallback 0 7).put (key "prototype")
    (.data (num p.ordinaryValue) true false false)
  declarations p (h.allocate replacement).2

def withArgs (p : Program) := ((assigned p).allocate (Arrays.build (some 4) 0 [])).2

theorem write (p : Program) :
    Objects.Set deny (start p) 8 (key "prototype") (num p.ordinaryValue) (.object 8) 1
      (.normal true,assigned p) := Objects.set_iff.mpr rfl

theorem missing (p : Program) :
    Get deny (assigned p) 6 (key Method.transcribed.spelling) (.object 6) 2
      (.normal .undef,assigned p) := get_iff.mpr rfl

theorem present (p : Program) :
    Get deny (assigned p) 6 (key Method.construct.spelling) (.object 6) 2
      (.normal (.object 5),assigned p) := get_iff.mpr rfl

theorem array (p : Program) :
    Arrays.literal (some 4) [] = some (Arrays.build (some 4) 0 []) ∧
    (assigned p).node 13 = none ∧
    (withArgs p).node 13 = some (Arrays.build (some 4) 0 []) ∧
    Get deny (withArgs p) 13 Assign.lengthKey (.object 13) 1 (.normal (num 0),withArgs p) :=
  ⟨rfl,rfl,rfl,get_iff.mpr rfl⟩

-- EvaluateCall computes all three argument expressions even when the
-- value obtained from Reflect was undefined. The ordinary newTarget
-- has a writable prototype and the number triggers realm fallback.
def dispatch (h : Store) (callee : V) (args : List V) : Option (Outcome Unit V) := do
  let [.object target,.object array,.object newTarget] := args | none
  match callee with
  | .primitive .undef => some (.typeError,h)
  | .object 5 =>
    guard (target = 12 ∧ newTarget = 8)
    let (.normal size,t) ← Objects.get deny h array Assign.lengthKey (.object array) 1 | none
    guard (Properties.same size (num 0))
    FunctionNew.Base.construct deny FunctionNew.noop 0 newTarget 1 t
  | _ => none

def invoke (p : Program) (m : Method) := do
  let (.normal f,h) ← Objects.get deny (assigned p) 6 (key m.spelling) (.object 6) 2 | none
  let (a,t) := h.allocate (Arrays.build (some 4) 0 [])
  dispatch t f [.object 12,.object a,.object 8]

theorem miss_call (p : Program) :
    invoke p .transcribed = some (.typeError,withArgs p) :=
  repack (get_iff.mp (missing p)) rfl

def fallback (p : Program) := ((withArgs p).allocate {prototype:=some 0}).2

theorem replacement (p : Program) :
    Get deny (withArgs p) 8 (key "prototype") (.object 8) 1 (.normal (num p.ordinaryValue),withArgs p) :=
  get_iff.mpr rfl

theorem actual_constructor (p : Program) :
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 8 1 (withArgs p)
      (.normal (.object 14),fallback p) ∧
    invoke p .construct = some (.normal (.object 14),fallback p) ∧
    (fallback p).node 14 = some {prototype:=some 0} := by
  have done : FunctionNew.Base.Constructed deny FunctionNew.noop 0 8 1 (withArgs p)
      (.normal (.object 14),fallback p) :=
    FunctionNew.Base.returned_primitive (x:=.undef) (replacement p) rfl rfl
  refine ⟨done,repack (get_iff.mp (present p)) ?_,rfl⟩
  change dispatch (withArgs p) (.object 5) [.object 12,.object 13,.object 8] = _
  rw [dispatch]
  exact repack (x:=()) rfl (repack (get_iff.mp (array p).2.2.2)
    (repack (x:=()) rfl (FunctionNew.Base.construct_iff.mpr done)))

end JsProof.Test262.SmSuperProxy
