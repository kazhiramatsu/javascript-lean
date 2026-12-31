import Test262ArgumentIsolationInvoke
import ObjectIteratorIndexedDrain

/-! A simple parameter list and a non-simple list share the three
actual arguments. In the latter the fresh array passed as argument zero
is destructured by one normal next, without replacing that actual. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)

structure Actuals where
  unpack : Bool
  a : Nat
  b : Nat
  c : Nat
  deriving Lean.ToExpr

def Actuals.values (q : Actuals) : List V :=
  [if q.unpack then .object 1 else num q.a,num q.b,num q.c]

def cell (n : Nat) := Arrays.build (some DescriptorScripts.root) 1 [some (num n)]

def Actuals.heap (q : Actuals) : DescriptorScripts.Store :=
  if q.unpack then
    let (i,t) := DescriptorScripts.fresh.allocate (cell q.a)
    {t with extra:={t.extra with arrays:=[i]}}
  else DescriptorScripts.fresh

def layout : Indexed.Layout := ⟨0,0⟩

def ops : Indexed.Ops Unit := Indexed.plain layout

def begin (s : Store) (i : ObjectId) := Indexed.start s i .value

theorem packed (a b c : Nat) :
    let q : Actuals := ⟨true,a,b,c⟩
    Arrays.literal (some DescriptorScripts.root) [some (num a)] = some (cell a) ∧
    q.heap.node 1 = some (cell a) ∧
    (cell a).own (Assign.indexKey 0) = some (.fresh (num a)) ∧
    (cell a).own Assign.lengthKey = some (Arrays.lengthDesc 1 true) :=
  ⟨rfl,rfl,rfl,rfl⟩

def unpackOne (m : Frame) : Option V := do
  let (j,w) ← Indexed.next ops (begin (project m) 1)
  let .primitive (.flag false) ← Indexed.read w.heap j IteratorResult.doneKey | none
  Indexed.read w.heap j IteratorResult.valueKey

def Unpacked (m : Frame) (v : V) :=
  ∃ j w, Indexed.Step ops (begin (project m) 1) (j,w) ∧
    Indexed.read w.heap j IteratorResult.doneKey = some (flag false) ∧
    Indexed.read w.heap j IteratorResult.valueKey = some v

theorem unpacked {m v} (ok : unpackOne m = some v) : Unpacked m v := by
  unfold unpackOne at ok
  obtain ⟨⟨j,w⟩,next,r⟩ := unpack ok
  obtain ⟨d,read,r⟩ := unpack r
  cases d with
  | primitive x =>
    cases x with
    | flag b =>
      cases b with
      | false => exact ⟨j,w,Indexed.step_iff.mp next,read,r⟩
      | true => cases r
    | _ => cases r
  | _ => cases r

end JsProof.Test262.ArgumentIteratorFrames
