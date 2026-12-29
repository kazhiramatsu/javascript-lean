import Test262HTMLDDAIterator
import Test262TypedArrayFamily

/-! Array.from constructs the empty result before calling the
iterator method. %TypedArray%.from first attempts to collect the
items, so allocation of a typed array is never reached. Test262's
factory parameter is unused but every visit makes a fresh host call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFrom
open Objects TypedArrays
open HTMLDDAGetMethod
open HTMLDDAIterator
open TypedArrayFamily (Family Features Factory)
open GeneratorMeta (key)

def arrayProto : ObjectId := 3
def src : ObjectId := 4
def plain : Object := {prototype := some root}
def home := (initial.allocate (Arrays.build (some root) 0 [])).2
def receiver := (home.allocate plain).2
def assigned := receiver.setNode src (plain.put iteratorKey (.fresh tag))
def withLog (events : Trace) : World := {assigned with extra := events}

theorem setup :
    Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1 (.normal tag,initial) ∧
    home.allocate plain = (src,receiver) ∧
    Objects.Set call receiver src iteratorKey tag (.object src) receiver.nodes.length
      (.normal true,assigned) := ⟨published,rfl,set_iff.mpr rfl⟩

inductive Branch where
  | array | typed
  deriving Repr, Lean.ToExpr

structure Program where
  branch : Branch
  typeError : Bool
  deriving Repr, Lean.ToExpr

def prepare (b : Branch) (h : World) : Option World := do
  let t ← method h src iteratorKey
  match b with
  | .array =>
    let o ← Arrays.literal (some arrayProto) []
    return (t.allocate o).2
  | .typed => return t

def run (b : Branch) (h : World) : Option (Outcome Trace ObjectId) := do
  let t ← prepare b h
  return Iteration.requireObject (Keyed.Constructor.call ops t src [] tag)

def Prepared (h : World) (b : Branch) (t : World) :=
  Method h src iteratorKey h ∧ match b with
  | .array => ∃ o id, Arrays.literal (some arrayProto) [] = some o ∧
      h.allocate o = (id,t) ∧ h.node id = none ∧ t.node id = some o
  | .typed => t = h

def Failed (h : World) (b : Branch) (t : World) :=
  ∃ u, Prepared h b u ∧ Rejected u src t ∧ run b h = some (.typeError,t)

def emptyResult := (assigned.allocate (Arrays.build (some arrayProto) 0 [])).2

theorem array_error : Failed assigned .array (after emptyResult src) := by
  let o := Arrays.build (some arrayProto) 0 []
  exact ⟨emptyResult,
    ⟨method_ok rfl,o,assigned.nodes.length,rfl,rfl,assigned.allocate_fresh o,assigned.node_allocate o⟩,
    rejected _ _,rfl⟩

def event := Event.call (.object src) []

theorem typed_error (log : Trace) :
    Failed (withLog log) .typed (withLog (log ++ [event])) :=
  ⟨withLog log,⟨method_ok rfl,rfl⟩,rejected _ _,rfl⟩

theorem difference :
    (after emptyResult src).nodes.length = assigned.nodes.length+1 ∧
    (after emptyResult src).extra = [event] ∧
    (withLog [event]).nodes = assigned.nodes := ⟨rfl,rfl,rfl⟩

inductive Row : List Element → Trace → Trace → Prop where
  | nil : Row [] log log
  | more : Family.numeric.contains k = true → Failed (withLog a) .typed (withLog b) →
      Row ks b c → Row (k::ks) a c

inductive Visits (half : Bool) : List Factory → Trace → Trace → Prop where
  | nil : Visits half [] log log
  | more : Row (Family.numeric.elements half) a b → Visits half fs b c →
      Visits half (f::fs) a c

theorem row {ks : List Element} (admitted : ∀ k ∈ ks, Family.numeric.contains k = true)
    (log : Trace) : ∃ z, Row ks log z ∧ z.length = log.length + ks.length := by
  induction ks generalizing log with
  | nil => exact ⟨log,.nil,rfl⟩
  | cons k ks ih =>
    obtain ⟨z,run,len⟩ := ih (fun i mem => admitted i (.tail k mem)) (log ++ [event])
    refine ⟨z,.more (admitted k (.head _)) (typed_error log) run,?_⟩
    rw [len,List.length_append,List.length_cons,List.length_cons,List.length_nil]
    exact Nat.add_right_comm _ 1 _

theorem rounds (half : Bool) (fs : List Factory) (log : Trace) :
    ∃ z, Visits half fs log z ∧
      z.length = log.length + (Family.numeric.elements half).length * fs.length := by
  have eligible := fun k h => ((Family.numeric.admitted k half).mp h).1
  induction fs generalizing log with
  | nil => exact ⟨log,.nil,rfl⟩
  | cons f fs ih =>
    obtain ⟨u,head,len⟩ := row eligible log
    obtain ⟨z,tail,size⟩ := ih u
    refine ⟨z,.more head tail,?_⟩
    rw [size,len,List.length_cons,Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_right_comm _ _ _

theorem helper (flags : Features) (half : Bool) :
    ∃ z, Visits half flags.factories [] z ∧
      z.length = (Family.numeric.elements half).length * flags.factories.length := by
  obtain ⟨z,run,size⟩ := rounds half flags.factories []
  exact ⟨z,run,by rw [size,List.length_nil,Nat.zero_add]⟩

theorem es2025 : ∃ z, Visits true (Features.mk true true false).factories [] z ∧ z.length = 80 :=
  helper ⟨true,true,false⟩ true

theorem immutable : ∃ z, Visits true (Features.mk true true true).factories [] z ∧ z.length = 90 :=
  helper ⟨true,true,true⟩ true

def check (p : Program) := p.typeError &&
  match run p.branch assigned with
  | some (.typeError,_) => true
  | _ => false

def Verified (p : Program) :=
  Get getter initial hostId (key "IsHTMLDDA") (.object hostId) 1 (.normal tag,initial) ∧
  Objects.Set call receiver src iteratorKey tag (.object src) receiver.nodes.length
    (.normal true,assigned) ∧ p.typeError = true ∧
  match p.branch with
  | .array => Failed assigned .array (after emptyResult src)
  | .typed => ∀ (flags : Features) (half : Bool),
      ∃ z, Visits half flags.factories [] z ∧
        z.length = (Family.numeric.elements half).length * flags.factories.length

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨setup.1,setup.2.2,(Bool.and_eq_true_iff.mp ok).1,?_⟩
  cases p.branch with
  | array => exact array_error
  | typed => exact helper

end JsProof.Test262.HTMLDDAFrom
