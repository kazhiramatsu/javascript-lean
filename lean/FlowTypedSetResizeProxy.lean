import FlowTypedSetResizeStore
import FlowBufferBoundaryResize
import FlowClassProxyGet
import FlowClassLinearFallback

/-! A trapped Get performs the resize inside the original trap and
checks the proxy invariant against the resulting target descriptor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResizeComposition
open TypedSetResize
open Objects (Heap Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (Operation Frame Action Phase Status)
open IteratorResize (Region owner)
open Flow.Linear (Code effect machine expansion sequence require fetch store)
open DataViewFlow (Trace)
open Values (Datum Number)
open GeneratorMeta (V)
variable {r : Region} {e : Element} {le : Bool} {b t u : Block} {k : Key}
  {i n m j : Nat} {x : Datum} {v : V} {p : Call} {q f : Frame} {act : Action}
  {phase : Phase} {result : Status}
open Flow.Linear (isolate isolate_eq)
open BufferBoundaryComposition (resizeBlock block_iff)
open GeneratorMeta (num flag)
open Objects.Resizable (resize)
variable {h : Heap State} {atCall : Option Nat}

def resizeAt (p : Call) (e : Element) (atCall : Option Nat) : Code Block Unit :=
  if p.trigger = atCall then
    (resizeBlock (p.after*e.bytes) true).bind fun _ => .done ()
  else .done ()

theorem resize_effect (p : Call) (e : Element) (atCall : Option Nat) (b : Block) :
    effect (resizeAt p e atCall) b = some ((),maybeResize p e atCall b) := by
  rw [resizeAt,maybeResize]
  by_cases hit : p.trigger = atCall
  · rw [ite_eq_left hit,ite_eq_left hit,sequence]
    have eq : effect (resizeBlock (p.after*e.bytes) true) b =
        some (resize 0 b (p.after*e.bytes) true) := by
      cases out : resize 0 b (p.after*e.bytes) true with
      | mk ok t =>
        exact Flow.Linear.trace_iff.mp (block_iff.mpr (Objects.Resizable.resize_iff.mp out))
    rw [eq]
    rfl
  · rw [ite_eq_right hit,ite_eq_right hit]; rfl

def invoke (p : Call) (e : Element) (k : Key) :
    Code (Heap State) (Objects.Completion V) := .read fun h =>
  if k = lengthKey then
    (isolate h.extra.block (resizeAt p e none)).bind fun info =>
      .write (heap info.2 h.extra.requested) (.done (.normal (num p.count)))
  else
    let next := h.extra.requested + 1
    (isolate h.extra.block (resizeAt p e (some next))).bind fun info =>
      .write (heap info.2 next) (.done (.normal (flag true)))

theorem invoke_effect (p : Call) (e : Element) (k : Key) (h : Heap State) :
    effect (invoke p e k) h = some (trap p e h.extra.block h.extra.requested k) := by
  rw [invoke,effect,trap]
  by_cases length : k = lengthKey
  · rw [ite_eq_left length,ite_eq_left length,sequence,isolate_eq,resize_effect]; rfl
  · rw [ite_eq_right length,ite_eq_right length]
    dsimp only
    rw [sequence,isolate_eq,resize_effect]; rfl

def dispatcher (p : Call) (e : Element) (fn id target : Nat) (k : Key) (self : V) :
    Code (Heap State) (Objects.Completion V) :=
  if fn = 3 ∧ id = 2 ∧ target = 0 ∧ self = .object 1 then invoke p e k else .done .typeError

theorem dispatch_iff (p : Call) (e : Element) (fn id target : Nat) (k : Key) (self : V) :
    Flow.Effect.Implements machine (dispatcher p e fn id target k self)
      (fun h => some ((hooks p e).read h fn id target k self)) := by
  intro h out t
  rw [Flow.Linear.runs_iff,dispatcher,hooks]
  dsimp only
  by_cases selected : fn = 3 ∧ id = 2 ∧ target = 0 ∧ self = .object 1
  · rw [ite_eq_left selected,ite_eq_left selected,invoke_effect]
  · rw [ite_eq_right selected,ite_eq_right selected]; exact Iff.rfl

def read (p : Call) (e : Element) (k : Key) : Code (Heap State) (Objects.Completion V) :=
  Flow.ProxyEffect.get (hooks p e).link 1
    (fun id => Flow.ObjectEffect.lift (fun h => some ((hooks p e).lookup h id .read)))
    (dispatcher p e) calls k (.object 1)

theorem read_effect (p : Call) (e : Element) (k : Key) (b : Block) (n : Nat) :
    effect (read p e k) (heap b n) = readProxy p e b n k :=
  Flow.Linear.effect_of_implements (Flow.ProxyEffect.get_iff (hooks p e) 1
    (fun _ => Flow.ObjectEffect.atomic _) (dispatch_iff p e) calls k (.object 1)) _

end JsProof.Test262.TypedSetResizeComposition
