import Test262ShadowEval
import ObjectBoundMetadataRules
import ObjectProxyDispatch

/-!
WrappedFunctionCreate and CopyNameAndLength (§§3.1.1–2). The caller
chooses the function prototype. Unlike Function.prototype.bind, the
name has no prefix and arity is computed with no captured parameters.
Both proxy descriptor lookup and ordinary getter calls can be abrupt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowWrap
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ShadowBase (V num str)
open Objects.BoundProperties (info lengthKey nameKey)
open Objects.BoundMetadata (SetInfo setInfo lengthValue)
open Outcome (after Then)

def title : V → V
  | .primitive (.text s) => .primitive (.text s)
  | _ => str ""

theorem unnamed (other : ∀ s, v ≠ Objects.Value.primitive (.text s)) : title v = str "" := by
  cases v with
  | primitive d =>
    cases d with
    | text s => exact False.elim (other s rfl)
    | _ => rfl
  | _ => rfl

def shell (callerProto : ObjectId) : Object := {prototype := some callerProto}

variable {S : Type}

def inspect (q : Proxies.Hooks S) (call : Calls S) (target : ObjectId) (h : Heap S)
    (has : Option Descriptor) :=
  match has with
  | none => some (Objects.Completion.normal Objects.Value.undef,h)
  | some _ => Proxies.get q call h target lengthKey (.object target)

def readLength (q : Proxies.Hooks S) (call : Calls S) (target : ObjectId) (h : Heap S) :=
  after (Proxies.own q h target lengthKey) fun d t => inspect q call target t d

def complete (id : ObjectId) (v : V) (h : Heap S) : Option (Outcome S ObjectId) := do
  let t ← setInfo h id nameKey (title v)
  return (.normal id,t)

def copy (q : Proxies.Hooks S) (call : Calls S) (proto target : ObjectId) (h : Heap S) :=
  let (id,s) := h.allocate (shell proto)
  after (readLength q call target s) fun n a => do
    let b ← setInfo a id lengthKey (lengthValue 0 n)
    after (Proxies.get q call b target nameKey (.object target)) (complete id)

def boundary : Outcome S ObjectId → Outcome S ObjectId
  | (.normal id,h) => (.normal id,h)
  | (_,h) => (.typeError,h)

def wrap (q : Proxies.Hooks S) (call : Calls S) (proto target : ObjectId) (h : Heap S) :=
  (copy q call proto target h).map boundary

def Inspected (q : Proxies.Hooks S) (call : Calls S) (target : ObjectId)
    (h : Heap S) : Outcome S V → Prop :=
  Then (Proxies.own q h target lengthKey)
    (fun d t out => inspect q call target t d = some out)

def Copied (q : Proxies.Hooks S) (call : Calls S) (proto target : ObjectId)
    (h : Heap S) (out : Outcome S ObjectId) :=
  let (id,s) := h.allocate (shell proto)
  Outcome.Follows (Inspected q call target s) (fun n a result =>
    ∃ b, SetInfo a id lengthKey (lengthValue 0 n) b ∧
      Then (Proxies.get q call b target nameKey (.object target))
        (fun y c result => ∃ t, SetInfo c id nameKey (title y) t ∧ result = (Objects.Completion.normal id,t))
        result) out

variable {q : Proxies.Hooks S} {call : Calls S} {proto target id : ObjectId}
  {h t a b : Heap S}

theorem length_iff :
    readLength q call target h = some out ↔ Inspected q call target h out :=
  Outcome.then_iff (fun _ _ => Iff.rfl)

theorem copy_iff :
    copy q call proto target h = some out ↔ Copied q call proto target h out := by
  unfold copy Copied
  apply Outcome.after_iff (fun _ => length_iff)
  intro n u
  refine Assign.bind_some_iff.trans ?_
  refine exists_congr fun v => and_congr BoundMetadata.set_iff ?_
  apply Outcome.then_iff
  intro y c
  unfold complete
  refine Assign.bind_some_iff.trans ?_
  refine exists_congr fun t => and_congr BoundMetadata.set_iff ?_
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem wrap_iff :
    wrap q call proto target h = some out ↔
      ∃ z, Copied q call proto target h z ∧ boundary z = out := by
  rw [wrap]
  constructor
  · intro ok
    obtain ⟨z,hit,done⟩ := Assign.map_some ok
    exact ⟨z,copy_iff.mp hit,done⟩
  · rintro ⟨z,ran,rfl⟩
    rw [copy_iff.mpr ran];rfl

theorem failed_own (bad :
    Proxies.own q (h.allocate (shell proto)).2 target lengthKey = some (.typeError,t)) :
    wrap q call proto target h = some (.typeError,t) :=
  wrap_iff.mpr ⟨_,.typeError (.typeError bad),rfl⟩

theorem thrown_length (problem : Inspected q call target (h.allocate (shell proto)).2
    (.throwValue err,t)) : wrap q call proto target h = some (.typeError,t) :=
  wrap_iff.mpr ⟨_,.thrown problem,rfl⟩

theorem thrown_name
    (len : Inspected q call target (h.allocate (shell proto)).2 (.normal x,a))
    (placed : SetInfo a h.nodes.length lengthKey (lengthValue 0 x) b)
    (bad : Proxies.get q call b target nameKey (.object target) = some (.throwValue err,t)) :
    wrap q call proto target h = some (.typeError,t) :=
  wrap_iff.mpr ⟨_,.normal len ⟨_,placed,.thrown bad⟩,rfl⟩

theorem copied (ok : wrap q call proto target h = some (.normal id,t)) :
    id = h.nodes.length ∧ h.node id = none ∧
      ∃ n x y u v w, Inspected q call target (h.allocate (shell proto)).2 (.normal n,u) ∧
        x = lengthValue 0 n ∧ SetInfo u id lengthKey x v ∧
        Proxies.get q call v target nameKey (.object target) = some (.normal y,w) ∧
        SetInfo w id nameKey (title y) t := by
  obtain ⟨⟨result,s⟩,ran,eq⟩ := wrap_iff.mp ok
  cases result with
  | typeError | throwValue => cases eq
  | normal i =>
    cases eq
    cases ran with
    | normal len next =>
      obtain ⟨b,set,reads⟩ := next
      cases reads with
      | normal get finished =>
        obtain ⟨_,placed,done⟩ := finished
        cases done
        exact ⟨rfl,h.allocate_fresh (shell proto),_,_,_,_,_,_,len,rfl,set,get,placed⟩

end JsProof.Test262.ShadowWrap
